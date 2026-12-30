from eng5 import *
import random
class CfgP(Cfg5):
    """Cfg5 + pricing of new replacement graphs"""
    def primal(s,t):
        "re-solve and return (a-form, c-form) over partitions so that A(piece)=vA.wA etc."
        rows=s.rows[-250:]; tl=(s.tl @ t)/(t @ s.tW); idx=np.array([r[0] for r in rows]); sc=np.array([r[1] for r in rows])[:,None]
        cA,cC=s.colA,s.colC; na=len(cA); R1=sc*s.pA[idx]; R2=s.pC[idx]/sc
        r=linprog(np.r_[np.zeros(na),s.cW[cC]],A_ub=np.hstack([-R1 @ s.MA[cA].T,-R2 @ s.MC[cC].T]),b_ub=-2*tl[idx],A_eq=[np.r_[s.aW[cA],np.zeros(len(cC))]],b_eq=[1.0],method='highs-ipm')
        if r.status: return None
        return s.MA[cA].T @ r.x[:na], s.MC[cC].T @ r.x[na:]
    def add(s,E,n,q=None):
        v=pvec(s.k,n,E,q); TR=M(s.k)[2]
        s.pA=np.vstack([s.pA,np.array(v[0],float)]);s.pC=np.vstack([s.pC,np.array(v[1],float)]);s.tl=np.vstack([s.tl,np.array(v[2],float) @ TR.T])
        s.extra=getattr(s,'extra',[])+[(n,E,q)]
    def price(s,t,T_=3,rng=random.Random(0),nmax=6):
        pr=s.primal(t)
        if pr is None: return 0
        va,vc=pr; k=s.k; WA=tuple(int(round(z)) for z in s.wA); WC=tuple(int(round(z)) for z in s.wC); tt=(M(k)[2].T @ t)/(t @ s.tW); mx=size(s.W); ty=['e','d','s','q','p']; t0=time.time(); cache={}
        def f(n,E,q):
            kk=(n,tuple(sorted(E)),q)
            if kk in cache: return cache[kk]
            if size(E)>mx or any(u==v for u,v,_ in E): return 9
            if q and any(v<k and q[u]==q[v] and t_ in('e','d') for u,v,t_ in E): return 9
            v=pvec(k,n,E,q)
            if (s.MA @ np.array(v[0],float)).max()<=0 or (s.MC @ np.array(v[1],float)).max()<=0: return 9
            if tuple(v[0])==WA and tuple(v[1])==WC: return 9   # the configuration itself
            x=float(np.dot(v[2],tt)); 
            r=9 if x<=1e-9 else float(np.dot(va,v[0]))*float(np.dot(vc,v[1]))/x**2
            cache[kk]=r; return r
        found=[]
        while time.time()-t0<T_:
            if rng.random()<.5: n,E,q=s.n,[tuple(e) for e in s.W],None
            else:
                it=s.items[rng.randrange(len(s.items))]; n,E,q=it[0],[tuple(e) for e in it[1]],it[2]
            cur=f(n,E,q); te=.05
            for _ in range(120):
                n2,E2,q2=n,list(E),q; m=rng.randrange(7)
                if m==0 and E2: j=rng.randrange(len(E2)); u,v,_t=E2[j]; E2[j]=(u,v,rng.choice(ty))
                elif m==1 and E2: E2.pop(rng.randrange(len(E2)))
                elif m==2: u,v=rng.sample(range(n),2); E2.append((min(u,v),max(u,v),rng.choice(ty)))
                elif m==3 and E2: j=rng.randrange(len(E2)); u,v,t_=E2[j]; w=rng.randrange(n); E2[j]=(min(u,w),max(u,w),t_) if w!=u else E2[j]
                elif m==4 and n<k+3: # new internal vertex on an edge
                    if E2: j=rng.randrange(len(E2)); u,v,t_=E2.pop(j); E2+=[(u,n,t_),(v,n,rng.choice(ty)),(rng.randrange(n),n,rng.choice(ty))]; n2=n+1
                elif m==5 and n>k: # contract internal vertex into other
                    w=rng.randrange(k,n); x=rng.randrange(n)
                    if x!=w:
                        g=lambda y:(x if y==w else y); g2=lambda y:(g(y)-1 if g(y)>w else g(y)); E2=[(min(g2(u),g2(v)),max(g2(u),g2(v)),t_) for u,v,t_ in E2 if g2(u)!=g2(v)]; n2=n-1
                elif m==6 and q is None and rng.random()<.3: q2=rng.choice(parts(k)[:-1])
                else: continue
                deg=[0]*n2
                for u,v,_t in E2: deg[u]+=1;deg[v]+=1
                if any(deg[x]==0 for x in range(k,n2)): continue
                x=f(n2,E2,q2)
                if x<=cur or rng.random()<np.exp((cur-x)/te): n,E,q,cur=n2,E2,q2,x
                te*=.97
                if cur<1-2e-4: found.append((cur,n,tuple(E),q))
        found=sorted(set(found),key=lambda z:(z[0],repr(z[1:])))[:6]
        for x,n,E,q in found: s.add(list(E),n,q)
        s.lastfound=found[:2]
        return len(found)
    def full(s,T_=50,rng=None,pt=2,log=None):
        t0=time.time(); hist=[]; rng=rng or random.Random(1); r=None
        while time.time()-t0<T_:
            r=s.minimise(max(2,T_-(time.time()-t0))); hist.append((r['res'],round(r.get('charge',r.get('charge_lower',0)),4)))
            if r['res']!='SURVIVES': break
            t=tg(s.k,np.log(r['g'])[None])[0]
            if not s.price(t,pt,rng) and not s.price(t,2*pt,rng): r['final']=True; break
        return r,hist
if __name__=='__main__':
    from multiprocessing import Pool
    def job(w):
        k,n,W=star(w); c=CfgP(k,n,W,[.5]*k,{3:10,4:10,5:8}[k]); r,h=c.full(55); return w,r,h,getattr(c,'extra',[])
    import multiprocessing as mp; mp.set_start_method('fork',force=True)
    for k,m in((3,10),(4,10),(5,8)): pool(k,m)
    with mp.Pool(12) as p:
        for w,r,h,ex in p.imap_unordered(job,['dds','ddd','ddq','dqq','ddss','ddds','dssq','dssss','ddsss','dsssq','dsssp','ddssp']):
            print(w,r['res'],r.get('final'),'first',h[0],'last',h[-1],'rounds',len(h),'p',r.get('p'),ex[-2:],flush=True)
