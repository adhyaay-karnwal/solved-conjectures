"""Minimise the true LP value v(g) over exteriors: v>=1 for all g <=> reducible (numerically)."""
from conf import *
from engc import tgv0,tgrad,setk
def pieces(name):
    if name in TRE: return TRE[name]
    if '-' in name: a,m,b=name.split('-'); k=len(a)+len(b); return k,k+2,[(i,k,t) for i,t in enumerate(a)]+[(k,k+1,m)]+[(len(a)+i,k+1,t) for i,t in enumerate(b)]
    return star(name)
TRE={}
def path3(a,m1,x,m2,b): # arms a at u, middle vertex w with arm x, arms b at v
    k=len(a)+len(x)+len(b); u,w,v=k,k+1,k+2; W=[(i,u,t) for i,t in enumerate(a)]+[(u,w,m1)]+[(len(a)+i,w,t) for i,t in enumerate(x)]+[(w,v,m2)]+[(len(a)+len(x)+i,v,t) for i,t in enumerate(b)]
    return k,k+3,W
TRE['ddd3']=path3('dd','d','d','d','dd'); TRE['ddd-dds-ddd']=path3('dd','d','s','d','dd'); TRE['dds-ddd-dds']=path3('ds','d','d','d','ds'); TRE['dds-ddq-dds']=path3('ds','d','q','d','ds'); TRE['ddq3']=path3('dq','d','q','d','dq')
def vmin(a):
    name,seed,T_=a; k,n,W=pieces(name); base={3:(10,3),4:(10,3),5:(8,2),6:(6,1)}[k]
    c=Conf(name,k,n,W,[.5]*len(W),base,('d','s')); setk(k); npr=k*(k-1)//2; rng=np.random.default_rng(seed); t0=time.time(); N=[];best=(9,None,None); nlp=0; res=[]; rg=random.Random(seed)
    PW=np.array(c.cuts)  # window cuts
    def V(lg):
        nonlocal nlp
        t=tgv0(k,lg); w=t @ c.tW; q=PW @ t/w; pen=max(0.,-q.min()); r=c.lp(tgv(k,lg)); nlp+=1
        if r[1] is None: return 9,pen
        N.append((2*sum(m*c.tl[i] for (i,_),m in c.last),c.ka)); return r[0],pen
    stage=0
    while time.time()-t0<T_:
        lg=np.full(npr,rng.uniform(-2,0.3))+rng.normal(size=npr)*rng.uniform(0,.5); D=.5; f=V(lg); m=f[0]+5*f[1]
        for it in range(60):
            if time.time()-t0>T_: break
            t,G=tgrad(k,lg); w=t @ c.tW; gw=G @ c.tW; A_=[];b_=[]
            for v,ka in N[-120:]: q=v @ t/w; A_.append(np.r_[(G @ v)/w-gw*q/w,-1,0]); b_.append(ka-q)
            for v in PW: q=v @ t/w; A_.append(np.r_[-((G @ v)/w-gw*q/w),0,-1]); b_.append(q)
            r=linprog(np.r_[np.zeros(npr),1,5],A_ub=np.array(A_),b_ub=b_,bounds=[(-D,D)]*npr+[(None,None),(0,None)],method='highs')
            if r.status: D*=.5; continue
            x=lg+r.x[:npr]; f2=V(x); m2=f2[0]+5*f2[1]
            if m2<m-1e-7: gain=m-m2; lg,f,m=x,f2,m2; D=min(1,D*1.7)
            else: D*=.4
            if D<1e-4: break
        t=tgv(k,lg); p=[float(t @ x/(t @ c.tW)) for x in c.pe]
        if f[1]<1e-4 and f[0]<best[0]:
            best=(f[0],lg,np.round(p,3))
        if best[1] is not None and stage<6: # strengthen pool at the best point
            c.lp(tgv(k,best[1])); 
            if c.price(tgv(k,best[1]),1.5,rg): best=(9,None,None); N.clear(); 
            stage+=1
        res.append(round(m,5))
    return name,seed,'vmin',round(best[0],5),'p',None if best[2] is None else best[2].tolist(),'lps',nlp,'pool',len(c.pA),'local minima',sorted(res)[:4]
if __name__=='__main__':
    J=[('ddd',1,20),('dds',1,20),('dd-d-dd',1,45),('dd-d-ds',1,45),('ds-d-dq',1,45),('dq-d-dq',1,45),('dd-q-dd',1,45),('ds-d-ds',1,45)]+[(x,1,75) for x in TRE]
    pool(4,10,3); pool(5,8,2)
    with mp.Pool(13) as p:
        for r in p.imap_unordered(vmin,J,chunksize=1): print(*r,flush=True)
