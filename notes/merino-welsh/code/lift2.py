import random, itertools, sys, time, math
from fractions import Fraction as F
from multiprocessing import Pool
# exact A,C,tau: q=-1 Potts frontier DP with python ints; tau by fraction-free determinant
W={'e':((1,-1),(1,1),(1,1)),'d':((1,-1),(1,3),(1,2)),'s':((-3,1),(1,1),(2,1)),'q':((-3,1),(5,9),(4,4)),'p':((9,-5),(1,3),(4,4))}
def canon(l):
    m={};return tuple(m.setdefault(x,len(m)) for x in l)
def Z(n,E,ax):
    order=[];left=set(range(n)); nb={v:set() for v in range(n)}
    for u,v,_ in E: nb[u].add(v);nb[v].add(u)
    act=set()
    while left:
        v=min(left,key=lambda v:(len([x for x in act if nb[x]-set(order)-{v}])+ (1 if nb[v]-set(order)-{v} else 0),-len(nb[v]&act),v)); order.append(v);left.discard(v);act.add(v)
    pos={v:i for i,v in enumerate(order)}; cur={():1}; fr=[]; last={v:max([pos[v]]+[pos[x] for x in nb[v]]) for v in range(n)}
    for i,v in enumerate(order):
        cur={canon(k+(99,)):x for k,x in cur.items()}; fr.append(v)
        for a,b,t in E:
            if max(pos[a],pos[b])!=i: continue
            w0,w1=W[t][ax]; ia,ib=fr.index(a),fr.index(b); new={}
            for k,x in cur.items():
                if k[ia]==k[ib]: new[k]=new.get(k,0)+x*(w0+w1)
                else:
                    new[k]=new.get(k,0)+x*w0; r=canon([k[ia] if z==k[ib] else z for z in k]); new[r]=new.get(r,0)+x*w1
            cur=new
        for u in [u for u in fr if last[u]<=i]:
            j=fr.index(u); fr.pop(j); new={}
            for k,x in cur.items():
                r=k[:j]+k[j+1:]; y=x*(1 if k[j] in r else -1); r=canon(r); new[r]=new.get(r,0)+y
            cur=new
    return abs(cur[()])
def tau(n,E):
    pre=1; M=[[F(0)]*n for _ in range(n)]
    for u,v,t in E:
        o,i=W[t][2]; pre*=o; w=F(i,o)
        if u!=v: M[u][u]+=w;M[v][v]+=w;M[u][v]-=w;M[v][u]-=w
    d=F(pre)
    for i in range(n-1):
        if M[i][i]==0: return F(0)
        d*=M[i][i]
        for j in range(i+1,n-1):
            f=M[j][i]/M[i][i]
            if f:
                for k in range(i,n-1): M[j][k]-=f*M[i][k]
    return d
def rho(n,E):
    a,c,t=Z(n,E,0),Z(n,E,1),tau(n,E)
    return None if t==0 or a==0 or c==0 else (F(a*c)/(t*t),a,c,t)
def job(seed):
    r=random.Random(seed); out=[]; t0=time.time(); n_=0; bad=[]; worst=(0,)
    while time.time()-t0<45:
        n=r.randint(2,6); m=r.randint(n,min(9,2*n+1)); mode=r.random(); ty='e' if mode<.35 else 'ds' if mode<.6 else 'dsqpe'
        E=[(r.randrange(i),i,r.choice(ty)) for i in range(1,n)]+[(*r.sample(range(n),2),r.choice(ty)) for _ in range(m-n+1)]
        g=rho(n,E)
        if g is None: continue
        L=[(u,v,t) if s else (u,v+n,t) for (u,v,t),s in ((e,r.random()<.5) for e in E)]
        L=L+[((u+n),(v+n) if v<n else v-n,t) for u,v,t in L]
        h=rho(2*n,L)
        if h is None: continue  # disconnected lift
        n_+=1; q=h[0]/g[0]**2; x=(float(q),float(F(h[1],g[1]**2)),float(F(h[2],g[2]**2)),float(h[3]/g[3]**2))
        if x[0]>worst[0]: worst=(*x,n,E,L[:len(E)])
        if q>1: bad.append((float(q),n,E))
    return n_,len(bad),worst
if __name__=='__main__':
    print(rho(4,[(a,b,'d') for a in range(4) for b in range(a)]))
    with Pool(14) as p: R=p.map(job,range(14))
    print('tested',sum(r[0] for r in R),'violations of rho(lift)<=rho^2:',sum(r[1] for r in R)); 
    for r in sorted(R,key=lambda r:-r[2][0])[:4]: print(r[2])
