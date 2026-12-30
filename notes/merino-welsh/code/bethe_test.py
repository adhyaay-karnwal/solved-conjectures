from lift2 import *
GG={'e':(1,0,1,0,1,1),'d':(1,2,1,2,2,1)}
def bw(t): # (aR,a0,bR,b0) from W: q=-1 weights: C: total=2bR+b0 ; both evaluated on closing: w0=bR.., use direct tables
    return {'e':(1,0,1,0),'d':(1,0,1,2),'s':(1,2,1,0),'q':(1,2,5,4),'p':(7,2,1,2)}[t]
# A side: digon: both parallel must agree: R=1,L=1,0=0 . s: 4 orientations: R,L,2 neutral. q: digon in series: 4: R,L,2. p: s||s: 16-2=14: R: (R,R),(R,0)x2,(0,R)x2 ->5, neutral 4 -> check below
def tab():
    import itertools
    def P(x,y,ax): # ax 0 acyclic, 1 totally cyclic
        if ax==0: return (x[0]*y[0]+x[0]*y[1]+x[1]*y[0], x[1]*y[1])
        T=(2*x[0]+x[1])*(2*y[0]+y[1]); r=x[0]*y[0]; return (r,T-2*r)
    def S(x,y,ax): return P(x,y,1-ax)
    e=(1,0); r={}
    for ax in(0,1):
        d=P(e,e,ax); s=S(e,e,ax); r[ax]={'e':e,'d':d,'s':s,'q':S(d,d,ax),'p':P(s,s,ax)}
    return r
TB=tab()
def forest(n,E,inc):
    """Bethe value of the weighted forest count that bounds A: weight aR in the forest, aR+a0 outside."""
    Z=[[.9,.9] for _ in E]
    def comb(v,skip):
        c=1;r=0
        for y in inc[v]:
            if y!=skip:
                aR,a0=TB[0][E[y[0]][2]]; p=Z[y[0]][y[1]]; b=aR+a0+aR*(1-p); c*=b; r+=aR*p/b
        return c,r
    for _ in range(400):
        N=[[0,0] for _ in E]
        for v in range(n):
            for x in inc[v]: r=comb(v,x)[1]; N[x[0]][1-x[1]]=r/(1+r)
        d=max(abs(N[k][i]-Z[k][i]) for k in range(len(E)) for i in(0,1)); Z=N
        if d<1e-12: break
    l=0
    for v in range(n): c,r=comb(v,None); l+=math.log(c*(1+r))
    for k,(u,v,t) in enumerate(E): aR,a0=TB[0][t]; l-=math.log(2*aR+a0-aR*Z[k][0]*Z[k][1])
    return l
def bethe(n,E):
    inc=[[] for _ in range(n)]
    for k,(u,v,_) in enumerate(E): inc[u].append((k,1)); inc[v].append((k,0))
    m=len(E); Zm=[[[0,0,0,1.0],[0,0,0,1.0]] for _ in E]; g=[[1.0,1.0] for _ in E]
    def comb(c,z,wR,w0):
        r=[0]*4
        for s in range(4):
            for t in range(4):
                x=c[s]*z[t]
                if x:
                    if t&2: r[s|2]+=x*wR
                    if t&1: r[s|1]+=x*wR
                    r[s|t]+=x*w0
        return r
    for _ in range(150):
        N=[[None]*2 for _ in E]; H=[[0]*2 for _ in E]
        for v in range(n):
            for x in inc[v]:
                c=[1,0,0,0]; s=0
                for y in inc[v]:
                    if y!=x:
                        t=E[y[0]][2]; c=comb(c,Zm[y[0]][y[1]],*TB[1][t]); w=W[t][2][1]/W[t][2][0]; h=g[y[0]][y[1]]; s+=w*h/(w+h)
                S=sum(c); N[x[0]][1-x[1]]=[q/S for q in c]; H[x[0]][1-x[1]]=s
        d=max(abs(H[k][i]-g[k][i])+abs(N[k][i][3]-Zm[k][i][3]) for k in range(m) for i in(0,1)); Zm,g=N,H
        if d<1e-11: break
    lc=lt=la=0
    for v in range(n):
        c=[1,0,0,0]; s=0
        for y in inc[v]:
            t=E[y[0]][2]; c=comb(c,Zm[y[0]][y[1]],*TB[1][t]); w=W[t][2][1]/W[t][2][0]; h=g[y[0]][y[1]]; s+=w*h/(w+h)
        lc+=math.log(c[3]); lt+=math.log(s)
    for k,(u,v,t) in enumerate(E):
        wR,w0=TB[1][t]; e=0
        for s in range(4):
            for r in range(4):
                x=Zm[k][0][s]*Zm[k][1][r]
                if (s|r)==3: e+=w0*x
                if r&2 and s&1: e+=wR*x
                if s&2 and r&1: e+=wR*x
        lc-=math.log(e); w=W[t][2][1]/W[t][2][0]; lt+=math.log(W[t][2][0])-math.log(1-w*w/((w+g[k][0])*(w+g[k][1]))); la+=math.log(2*TB[0][t][0]+TB[0][t][1])
    return min(la,forest(n,E,inc)),lc,lt
def job(seed):
    r=random.Random(seed); t0=time.time(); n_=0; bad=[]; mn=(9,); sm=(9,)
    while time.time()-t0<45:
        n=r.randint(2,7); E=[(r.randrange(i),i,None) for i in range(1,n)]; deg=[0]*n
        for u,v,_ in E: deg[u]+=1;deg[v]+=1
        lp=r.random()<.0
        for _ in range(60):
            lo=[v for v in range(n) if deg[v]<3]
            if not lo: break
            u=r.choice(lo); v=r.choice([x for x in range(n) if x!=u]); E.append((u,v,None)); deg[u]+=1;deg[v]+=1
        for _ in range(r.choice([0,0,0,1,2])): u,v=r.sample(range(n),2); E.append((u,v,None))
        ty=r.choice(['d','ds','ds','dsq','dsqp','s']); E=[(u,v,r.choice(ty)) for u,v,_ in E]
        g=rho(n,E)
        if g is None: continue
        b=bethe(n,E); n_+=1; lr=math.log(g[0]); lb=b[0]+b[1]-2*b[2]; q=lr-lb
        if q<mn[0]: mn=(q,lr,lb,n,E)
        if lb<sm[0]: sm=(lb,lr,n,E)
        if q<-1e-9: bad.append(q)
    return n_,len(bad),mn,sm
if __name__=='__main__':
    print('gadget tables',TB); b=bethe(2,[(0,1,'d'),(0,1,'d'),(0,1,'d')]); print('cubic doubled per vertex',(b[0]+b[1]-2*b[2])/2,'expect 0.021208'); b=bethe(2,[(0,1,'d'),(0,1,'d'),(0,1,'q')]); print((b[0]+b[1]-2*b[2])/2,'expect 0.009129')
    with Pool(14) as p: R=p.map(job,range(14))
    print('tested',sum(r[0] for r in R),'violations of rho>=rho_tree:',sum(r[1] for r in R))
    for r in sorted(R,key=lambda r:r[2][0])[:4]: print('min diff',r[2])
    for r in sorted(R,key=lambda r:r[3][0])[:3]: print('min tree value',r[3])
