import os
for k_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k_]='1'
import itertools, functools, numpy as np, time, sys, pickle
from scipy.optimize import linprog
import red
from red import T,INT,canon,parts,Agens,Cgens,steiner
WIN={'d':(.635,.772),'s':(.228,.365),'q':(.490,.547),'p':(.453,.510)}
def size(ed): return sum(T[t][3] for _,_,t in ed)
@functools.lru_cache(None)
def PI(k): 
    L=parts(k); return L,{p:i for i,p in enumerate(L)}
def pvec(k,n,ed,idp=None,use=None):
    """vectors over partitions of terminals for A,C and for tree (forest partition: every internal vertex attached).
    use: index of an edge forced to be in the tree (tree vector only)."""
    L,ix=PI(k); out=[]
    for ax in (0,1):
        cur={tuple(range(n)):1}
        if idp: cur={canon(list(idp)+[100+x for x in range(k,n)]):1}
        for u,v,t in ed:
            w0,w1=T[t][ax]; new={}
            for p,x in cur.items():
                if p[u]==p[v]:
                    y=x*(w0+w1)
                    if y: new[p]=new.get(p,0)+y
                else:
                    if w0: new[p]=new.get(p,0)+x*w0
                    if w1:
                        a,b=p[u],p[v]; r=canon([a if z==b else z for z in p]); new[r]=new.get(r,0)+x*w1
            cur=new
        vec=[0]*len(L)
        s=(-1)**(n-k)
        for t in ed: s*=INT[t[2]]
        if idp: s*=(-1)**(k-max(idp)-1)
        if ax==1: s=1
        for p,x in cur.items():
            c=max(p)+1; q=canon(p[:k]); vec[ix[q]]+=s*x*(-1)**(c-max(q)-1)
        out.append(vec)
    out.append(tvec(k,n,ed,idp,use)); return out
def tvec(k,n,ed,idp=None,use=None):
    L,ix=PI(k); st=canon(list(idp)+[100+x for x in range(k,n)]) if idp else tuple(range(n))
    cur={st:1}
    for j,(u,v,t) in enumerate(ed):
        o,i=T[t][2]; new={}
        for p,x in cur.items():
            if use!=j and o: new[p]=new.get(p,0)+x*o
            if p[u]!=p[v]:
                a,b=p[u],p[v]; r=canon([a if z==b else z for z in p]); new[r]=new.get(r,0)+x*i
        cur=new
    vec=[0]*len(L)
    for p,x in cur.items():
        q=canon(p[:k])
        if max(q)==max(p): vec[ix[q]]+=x
    return vec
@functools.lru_cache(None)
def mats(k):
    """MA (gens x parts), MC, and join structure for tree"""
    L,ix=PI(k); K=len(L)
    def join(p,q):
        lab=list(range(k))
        for w in (p,q):
            for x in range(k):
                y=w.index(w[x])
                if lab[x]!=lab[y]: r1,r2=lab[y],lab[x]; lab=[r1 if z==r2 else z for z in lab]
        return canon(lab)
    J=[[max(join(p,q))+1 for q in L] for p in L]; Jm=np.array(J)
    S=(-1.0)**Jm
    MA=[];MC=[]
    for E in Agens(k): MA.append((-1)**k*(S @ np.array(pvec(k,k,list(E))[0],float)))
    for p,m0,Tr in Cgens(k):
        b=max(p)+1; rep=[p.index(j) for j in range(b)]; f=lambda x: rep[x] if x<b else k+x-b
        v=pvec(k,k+m0-b,[(f(u),f(v),t) for u,v,t in Tr],p)[1]; MC.append(-(S @ np.array(v,float)))
    # tree pairing: forests of exterior with partition p glued to piece partition q is a tree iff join is one block and rank adds
    TR=np.array([[1.0 if J[i][j]==1 and (k-max(p)-1)+(k-max(q)-1)==k-1 else 0 for j,q in enumerate(L)] for i,p in enumerate(L)])
    return np.array(MA),np.array(MC),TR
@functools.lru_cache(None)
def gform(k):
    """monomials: list per partition of forests as edge index lists"""
    pr=list(itertools.combinations(range(k),2)); L,ix=PI(k); F=[[] for _ in L]
    for m in range(k):
        for E in itertools.combinations(range(len(pr)),m):
            lab=list(range(k));ok=True
            for e in E:
                a,b=lab[pr[e][0]],lab[pr[e][1]]
                if a==b: ok=False;break
                lab=[a if z==b else z for z in lab]
            if ok: F[ix[canon(lab)]].append(E)
    return F
def tg(k,lg):
    "lg: batch x npairs -> batch x parts, exterior forest vector (normalised by max)"
    F=gform(k); out=np.zeros((len(lg),len(F)))
    g=np.exp(lg)
    for i,fs in enumerate(F):
        for E in fs:
            x=np.ones(len(lg))
            for e in E: x=x*g[:,e]
            out[:,i]+=x
    return out/out.max(axis=1,keepdims=True)
def perm_edges(ed,pm,k): return [((pm[u] if u<k else u),(pm[v] if v<k else v),t) for u,v,t in ed]
def key(k,vec): return tuple(map(tuple,vec))
def buildpool(k,maxsz,extra=()):
    fn=f'pool_{k}_{maxsz}.pkl'
    if os.path.exists(fn): return pickle.load(open(fn,'rb'))
    ty=['e','d','s','q','p']; seen={}
    def put(n,E,q=None):
        sz=size(E)
        if sz>maxsz: return
        v=pvec(k,n,E,q); kk=key(k,v)
        if kk not in seen or seen[kk][0]>sz: seen[kk]=(sz,n,E,q)
    pr=list(itertools.combinations(range(k),2))
    # direct graphs possibly after identification
    for q in parts(k):
        reps=[q.index(j) for j in range(max(q)+1)]; b=len(reps); pp=list(itertools.combinations(reps,2))
        for m in range(0,4 if k<=4 else 3):
            for E in itertools.combinations(pp,m):
                for tt in itertools.product(ty,repeat=m): put(k,[(u,v,t) for (u,v),t in zip(E,tt)],q)
        # star with one internal vertex on >=3 blocks (+ optional edge)
        for r in range(3,b+1):
            for sub in itertools.combinations(reps,r):
                for tt in itertools.product(ty,repeat=r):
                    E=[(u,k,t) for u,t in zip(sub,tt)]
                    if size(E)>maxsz: continue
                    put(k+1,E,q)
                    for (u,v) in pp:
                        for t in ('d','s','e'):
                            if size(E)+T[t][3]<=maxsz and (k<=4): put(k+1,E+[(u,v,t)],q)
        # two internal vertices, 2+2 on four blocks
        if b>=4:
            for sub in itertools.combinations(reps,4):
                a=sub[0]
                for x in sub[1:]:
                    y,z=[w for w in sub[1:] if w!=x]
                    for tt in itertools.product(['d','s','q'] if k>4 else ['e','d','s','q'],repeat=5):
                        E=[(a,k,tt[0]),(x,k,tt[1]),(y,k+1,tt[2]),(z,k+1,tt[3]),(k,k+1,tt[4])]
                        if size(E)<=maxsz: put(k+2,E,q)
    items=list(seen.values()); V=[pvec(k,n,E,q) for _,n,E,q in items]
    MA,MC,TR=mats(k)
    res=(items,np.array([v[0] for v in V],float) @ MA.T,np.array([v[1] for v in V],float) @ MC.T,np.array([v[2] for v in V],float) @ TR.T)
    pickle.dump(res,open(fn,'wb')); return res
class Cfg:
    def __init__(s,k,n,W,charge,win=True,maxsz=None):
        "charge: list of weights per edge for tree-connection probability"
        s.k,s.n,s.W=k,n,W; sz=size(W); MA,MC,TR=mats(k)
        v=pvec(k,n,W); s.aW=np.array(v[0],float) @ MA.T; s.cW=np.array(v[1],float) @ MC.T; s.tW=np.array(v[2],float) @ TR.T
        s.pe=[np.array(tvec(k,n,W,None,j),float) @ TR.T for j in range(len(W))]
        s.ch=sum(c*p for c,p in zip(charge,s.pe))
        items,al,cl,tl=buildpool(k,maxsz or sz); szs=np.array([i[0] for i in items])
        sel=(szs<=sz)&~((al==s.aW).all(1)&(cl==s.cW).all(1)&(tl==s.tW).all(1))
        s.items=[it for it,b in zip(items,sel) if b]; s.al,s.cl,s.tl=al[sel],cl[sel],tl[sel]
        s.cuts=[]
        if win:
            for (u,w,t),p in zip(W,s.pe): s.cuts+= [p-WIN[t][0]*s.tW, WIN[t][1]*s.tW-p]
        s.act=[]
    def lp(s,t,it=40,tol=1e-5):
        tW=t @ s.tW; tl=(s.tl @ t)/tW; na=len(s.aW); al,cl=s.al,s.cl
        sa=al.max(); 
        if not hasattr(s,'rows'): s.rows=[]
        rows=list(s.rows[-150:]) or [(i,1.0) for i in np.argsort(-tl)[:30]]
        for _ in range(it):
            idx=np.array([r[0] for r in rows]); sc=np.array([r[1] for r in rows])[:,None]
            r=linprog(np.r_[np.zeros(na),s.cW],A_ub=np.hstack([-sc*al[idx],-cl[idx]/sc]),b_ub=-2*tl[idx],A_eq=[np.r_[s.aW,np.zeros(len(s.cW))]],b_eq=[1.0],method='highs')
            if r.status!=0: return (1e9,None) if r.status==2 else (float('nan'),None)
            mu=-r.ineqlin.marginals; ka=-r.eqlin.marginals[0]
            x=r.x;Ai=al @ x[:na];Ci=cl @ x[na:]; viol=tl-np.sqrt(np.maximum(Ai*Ci,0))
            good=np.where(mu>1e-10)[0]
            if r.fun>1.0+1e-3 or viol.max()<tol: break
            top=np.argsort(-viol)[:15]; top=top[viol[top]>tol]
            rows=[rows[j] for j in range(len(rows)) if r.slack[j]<.5]+[(int(i),float(np.sqrt(max(Ci[i],1e-6)/max(Ai[i],1e-6)))) for i in top]
        s.rows=(getattr(s,'rows',[])+[rows[j] for j in good])[-300:]
        s.last=[(rows[j],mu[j]) for j in good]; s.ka=ka
        # certificate cut: sum mu*tau_i <= sqrt(ka) tau_W  (ka>0)
        cut=np.sqrt(max(ka,0))*s.tW-sum(m*s.tl[i] for (i,_),m in s.last)
        return r.fun,cut
    def minimise(s,T_=50,thr=None,seed=0,verbose=False):
        rng=np.random.default_rng(seed); npr=s.k*(s.k-1)//2; t0=time.time(); X=rng.uniform(-5,3,(40000,npr)); it=0; elite=None; lb=None
        stall=0
        while time.time()-t0<T_:
            C=np.array(s.cuts)
            def score(lg):
                t=tg(s.k,lg); w=t @ s.tW; q=(t @ C.T)/w[:,None]; pen=np.minimum(q,0).sum(1); return (t @ s.ch)/w-40*pen, pen
            P=X if elite is None else np.vstack([elite,rng.uniform(-6,4,(8000,npr))])
            f,_=score(P); o=np.argsort(f)[:60]; E=P[o]; sig=.8
            for r in range(45):
                Q=np.vstack([E,np.repeat(E,20,0)+rng.normal(size=(len(E)*20,npr))*sig*rng.choice([.1,.4,1],(len(E)*20,1))]); f,pen=score(Q); o=np.argsort(f)[:60]; E=Q[o]; sig*=.85
            elite=E; b=E[0]; fb=f[o[0]]; pb=pen[o[0]]
            if pb<-1e-4: return dict(res='REDUCIBLE',it=it,time=time.time()-t0,cuts=len(s.cuts))
            t=tg(s.k,b[None])[0]; v,cut=s.lp(t); it+=1; p=[float(t @ x/(t @ s.tW)) for x in s.pe]
            if verbose: print(it,round(fb,4),round(v,4),np.round(p,3),flush=True)
            if v!=v or cut is None: return dict(res='LPFAIL',v=v,it=it,charge=float(fb))
            if v<=1+1e-5: return dict(res='SURVIVES',charge=float(fb),p=np.round(p,4),g=np.round(np.exp(b),4),v=v,it=it)
            if thr is not None and fb>thr: return dict(res='OK>=thr',charge=float(fb),it=it)
            cv=cut/ max(1e-9,np.abs(cut).max())
            s.cuts.append(cut)
        return dict(res='TIME',charge_lower=float(fb),v=v,p=np.round(p,4),it=it)
def star(ts): return len(ts),len(ts)+1,[(i,len(ts),t) for i,t in enumerate(ts)]
