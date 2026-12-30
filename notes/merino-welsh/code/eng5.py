"""k-terminal engine storing only partition vectors; column+row generation."""
from eng import *
import eng, red
_old=red.steiner
@functools.lru_cache(None)
def steiner_fast(m):
    if m<=2: return _old(m)
    seen=set();res=[]
    for st in range(0,m-1):
        n=m+st
        for pr in itertools.product(range(n),repeat=n-2):
            if any(pr.count(x)<2 for x in range(m,n)): continue
            deg=[1+pr.count(x) for x in range(n)]; E=[]
            for x in pr:
                l=deg.index(1); E.append((min(l,x),max(l,x))); deg[l]-=1; deg[x]-=1
            u,v=[i for i in range(n) if deg[i]==1]; E.append((u,v))
            # canonical splits: tree as set of (bipartition) - use edge splits + incident labelled info
            ke=min(tuple(sorted(tuple(sorted((x if x<m else m+q[x-m]) for x in e)) for e in E)) for q in itertools.permutations(range(st)))
            if (st,ke) not in seen: seen.add((st,ke)); res.append((n,tuple((a,b,'e') for a,b in ke)))
    return res
red.steiner=steiner_fast
@functools.lru_cache(None)
def M(k):
    fn=f'mats_{k}.pkl'
    if os.path.exists(fn): return pickle.load(open(fn,'rb'))
    red.Cgens.cache_clear(); r=eng.mats(k)
    # drop duplicate and scaled rows
    def uniq(X):
        s={}
        for x in X:
            m=np.abs(x).max()
            if m>0: s.setdefault(tuple(np.round(x/m,9)),x)
        return np.array(list(s.values()))
    r=(uniq(r[0]),uniq(r[1]),r[2]); pickle.dump(r,open(fn,'wb')); return r
def pool(k,maxsz,lim=2,ty=('e','d','s','q','p'),starplus=True,H=True):
    fn=f'pv_{k}_{maxsz}_{lim}.npz'
    if os.path.exists(fn):
        z=np.load(fn,allow_pickle=True); return z['sz'],z['A'],z['C'],z['T'],z['it']
    seen={}
    def put(n,E,q=None):
        sz=size(E)
        if sz>maxsz: return
        v=pvec(k,n,E,q); kk=key(k,v)
        if kk not in seen or seen[kk][0]>sz: seen[kk]=(sz,n,E,q,v)
    for q in parts(k):
        reps=[q.index(j) for j in range(max(q)+1)]; b=len(reps); pp=list(itertools.combinations(reps,2))
        for m in range(0,lim+1):
            for E in itertools.combinations(pp,m):
                for tt in itertools.product(ty,repeat=m): put(k,[(u,v,t) for (u,v),t in zip(E,tt)],q)
        for r in range(3,b+1):
            for sub in itertools.combinations(reps,r):
                for tt in itertools.product(ty,repeat=r):
                    E=[(u,k,t) for u,t in zip(sub,tt)]; s0=size(E)
                    if s0>maxsz: continue
                    put(k+1,E,q)
                    if starplus and s0+2<=maxsz:
                        for (u,v) in pp:
                            for t in ('d','s'): put(k+1,E+[(u,v,t)],q)
        if b>=4 and H:
            for r in (4,5):
              for sub in itertools.combinations(reps,r):
                for l in itertools.combinations(sub,2):
                    rest=[w for w in sub if w not in l]
                    if r==4 and l[0]!=sub[0]: continue
                    for tt in itertools.product('ds' if r==5 else 'dsq',repeat=r+1):
                        E=[(w,k,t) for w,t in zip(l,tt)]+[(w,k+1,t) for w,t in zip(rest,tt[2:])]+[(k,k+1,tt[-1])]
                        if size(E)<=maxsz: put(k+2,E,q)
    I=list(seen.values()); it=np.empty(len(I),object)
    for i,x in enumerate(I): it[i]=x[1:4]
    r=(np.array([x[0] for x in I]),np.array([x[4][0] for x in I],float),np.array([x[4][1] for x in I],float),np.array([x[4][2] for x in I],float) @ M(k)[2].T,it)
    np.savez(fn,sz=r[0],A=r[1],C=r[2],T=r[3],it=it); return r
class Cfg5(Cfg):
    def __init__(s,k,n,W,charge,maxsz,lim=2):
        s.k,s.n,s.W=k,n,W; sz=size(W); s.MA,s.MC,TR=M(k); v=pvec(k,n,W)
        s.wA,s.wC=np.array(v[0],float),np.array(v[1],float); s.tW=np.array(v[2],float) @ TR.T
        s.aW=s.MA @ s.wA; s.cW=s.MC @ s.wC
        s.pe=[np.array(tvec(k,n,W,None,j),float) @ TR.T for j in range(len(W))]; s.ch=sum(c*p for c,p in zip(charge,s.pe))
        S,A_,C_,T_,it=pool(k,maxsz,lim); sel=(S<=sz)&~((A_==s.wA).all(1)&(C_==s.wC).all(1))
        s.pA,s.pC,s.tl,s.items=A_[sel],C_[sel],T_[sel],it[sel]; s.cuts=[]; s.rows=[]
        s.colA=list(np.random.default_rng(0).permutation(len(s.MA))[:80]); s.colC=list(np.random.default_rng(1).permutation(len(s.MC))[:80])
        for (u,w,t),p in zip(W,s.pe): s.cuts+=[p-WIN[t][0]*s.tW,WIN[t][1]*s.tW-p]
    def lp(s,t,it=80,tol=1e-5):
        tl=(s.tl @ t)/(t @ s.tW); rows=list(s.rows[-150:]) or [(int(i),1.0) for i in np.argsort(-tl)[:40]]
        cA,cC=s.colA,s.colC
        for q in range(it):
            idx=np.array([r[0] for r in rows]); sc=np.array([r[1] for r in rows])[:,None]
            RA=sc*s.pA[idx]; RC=s.pC[idx]/sc; na=len(cA)
            r=linprog(np.r_[np.zeros(na),s.cW[cC],0],A_ub=np.hstack([-RA @ s.MA[cA].T,-RC @ s.MC[cC].T,np.zeros((len(rows),1))]),b_ub=-2*tl[idx],A_eq=[np.r_[s.aW[cA],np.zeros(len(cC)),0]],b_eq=[1.0],method='highs')
            if r.status!=0:
                return (1e9,None) if r.status==2 else (float('nan'),None)
            mu=-r.ineqlin.marginals; ka=-r.eqlin.marginals[0]; good=np.where(mu>1e-10)[0]
            # price columns: need MA @ (sum mu s A) <= ka*aW ; MC @ (..)<=cW
            vA=s.MA @ (mu @ RA)-ka*s.aW; vC=s.MC @ (mu @ RC)-s.cW
            nA=[int(i) for i in np.argsort(-vA)[:25] if vA[i]>1e-7*(1+abs(s.aW[i])) and i not in cA]; nC=[int(i) for i in np.argsort(-vC)[:25] if vC[i]>1e-7*(1+abs(s.cW[i])) and i not in cC]
            cA+=nA; cC+=nC
            x=r.x; Ai=s.pA @ (s.MA[cA[:na]].T @ x[:na]); Ci=s.pC @ (s.MC[cC[:len(x)-na-1]].T @ x[na:-1]); viol=tl-np.sqrt(np.maximum(Ai*Ci,0))
            if nA or nC:
                if viol.max()<tol: continue
            elif r.fun>1.001 or viol.max()<tol: break
            top=np.argsort(-viol)[:20]; top=top[viol[top]>tol]
            rows=[rows[j] for j in range(len(rows)) if r.slack[j]<.7]+[(int(i),float(np.sqrt(max(Ci[i],1e-6)/max(Ai[i],1e-6)))) for i in top]
        else: return float('nan'),None
        s.rows=(s.rows+[rows[j] for j in good])[-300:]; s.last=[(rows[j],mu[j]) for j in good]; s.ka=ka
        return r.fun,np.sqrt(max(ka,0))*s.tW-sum(m*s.tl[i] for (i,_),m in s.last)
