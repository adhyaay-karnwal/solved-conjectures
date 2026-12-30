from conf import *
import networkx as nx
EXP={'e':lambda a,b,f:[(a,b)],'d':lambda a,b,f:[(a,b)]*2,'s':lambda a,b,f:(lambda x:[(a,x),(x,b)])(f()),'q':lambda a,b,f:(lambda x:[(a,x)]*2+[(x,b)]*2)(f()),'p':lambda a,b,f:(lambda x,y:[(a,x),(x,b),(a,y),(y,b)])(f(),f())}
def expand(n,ed,q=None):
    c=itertools.count(1000); f=lambda:next(c); E=[]
    for u,v,t in ed: E+=EXP[t](u,v,f)
    if q: r=lambda x:(q.index(q[x]) if x<len(q) else x); E=[(r(u),r(v)) for u,v in E]
    return E
def tutte_counts(E):
    """independent: A, C by deletion-contraction with memo, tau by determinant"""
    from functools import lru_cache
    def comps(E,V):
        p={v:v for v in V}
        def f(x):
            while p[x]!=x: x=p[x]
            return x
        for u,v in E: p[f(u)]=f(v)
        return len({f(v) for v in V})
    @lru_cache(None)
    def T(E,x,y):
        if not E: return 1
        (u,v),R=E[0],E[1:]
        if u==v: return y*T(R,x,y)
        V={a for e in E for a in e}
        con=norm([(u if a==v else a,u if b==v else b) for a,b in R])
        if comps(R,V)>comps(E,V): return x*T(con,x,y)
        return T(norm(R),x,y)+T(con,x,y)
    def norm(E):
        m={}; 
        E=sorted(tuple(sorted(e)) for e in E)
        return tuple(sorted(tuple(sorted((m.setdefault(a,len(m)),m.setdefault(b,len(m))))) for a,b in E))
    e=norm(E); return T(e,2,0),T(e,0,2),T(e,1,1)
def go(a):
    name,seed=a; c=load(name); rng=random.Random(seed); k=c.k; bad=[];n=0;t0=time.time(); adm=0
    while time.time()-t0<40:
        # random bridgeless exterior with nonadjacent terminals, small
        m=rng.choice([1,2]); V=list(range(k))+[500+i for i in range(m)]
        H=[(t,500+rng.randrange(m)) for t in range(k) for _ in range(2)]+([(500,501)]*2 if m>1 else [])
        if k<=4: H+= [(rng.randrange(k),500) for _ in range(rng.randrange(2))]
        for _ in range(4):
            i=rng.randrange(len(c.items)) if hasattr(c,'items') else None
            it=c.items[i]; n2,E,q=(it[0],list(it[1]),it[2])
            if k==5 and size(E)>6: continue
            G=H if not q else [tuple((q.index(q[x]) if x<k else x) for x in e) for e in H]
            full_=list(G)+expand(n2,E,q); A0,C0,T0=tutte_counts(full_); n+=1
            if A0>0 and C0>0: adm+=1
            else: bad.append(('inadm',n2,E,q,A0,C0))
            # engine: exterior vectors in partition coordinates from H itself
            vH=[0]*3
            L,ix=PI(k); hn=k+m; ed=[(u if u<k else u-500+k, v if v<k else v-500+k,'e') for u,v in H]
            pv=pvec(k,hn,ed); v=pvec(k,n2,E,q); J=np.array([[(-1.0)**(len(set(canon_join(p,r,k)))) for r in L] for p in L]) if (k not in Jc) else Jc[k]; Jc[k]=J
            a_=(-1)**k*np.array(pv[0],float) @ J @ np.array(v[0],float); c_=-np.array(pv[1],float) @ J @ np.array(v[1],float); t_=np.array(pv[2],float) @ M(k)[2] @ np.array(v[2],float)
            # internal loops (dropped digon blocks) do not occur in listed pieces
            if (round(a_),round(c_),round(t_))!=(A0,C0,T0): bad.append(('mismatch',n2,E,q,(a_,c_,t_),(A0,C0,T0)))
    return name,seed,n,adm,bad[:3],len(bad)
Jc={}
def canon_join(p,q,k):
    lab=list(range(k))
    for w in (p,q):
        for x in range(k):
            y=w.index(w[x])
            if lab[x]!=lab[y]: r1,r2=lab[y],lab[x]; lab=[r1 if z==r2 else z for z in lab]
    return lab
if __name__=='__main__':
    with mp.Pool(10) as p:
        for r in p.imap_unordered(go,[('dds',1),('ddq',2),('ddss',1),('ddss',2),('dssq',3),('ddds',1),('dsssq',1),('dsssq',2),('dsssp',3),('dssss',4)]): print(*r,flush=True)
