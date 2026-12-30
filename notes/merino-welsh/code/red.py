"""Reducibility of k-terminal pieces W (Merino-Welsh). Exterior: a in cone of connected simple graphs on terminals,
c in cone of (partition, tree on blocks), tau by response conductances g."""
import itertools, functools, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
def parts(k):
    def rec(i,lab,m):
        if i==k: yield tuple(lab); return
        for x in range(m+1): yield from rec(i+1,lab+[x],max(m,x+1))
    return list(rec(0,[],0))
def canon(l):
    m={};return tuple(m.setdefault(x,len(m)) for x in l)
# graph = (nverts, edges list of (u,v,type)); terminals are 0..k-1 ; evaluate Z(q=-1) sums over subsets by DP on partitions
TW={}
def ser(x,y): return (-x[0]*y[0]+x[0]*y[1]+x[1]*y[0],x[1]*y[1])
def par(x,y): return (x[0]*y[0],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def tser(x,y): return (x[0]*y[1]+x[1]*y[0],x[1]*y[1])
def tpar(x,y): return (x[0]*y[0],x[0]*y[1]+x[1]*y[0])
e=((1,-1),(1,1),(1,1),1)   # (A(w0,w1),C(w0,w1),tree(out,in),edges)
def S(x,y): return (ser(x[0],y[0]),ser(x[1],y[1]),tser(x[2],y[2]),x[3]+y[3])
def P(x,y): return (par(x[0],y[0]),par(x[1],y[1]),tpar(x[2],y[2]),x[3]+y[3])
T={'e':e,'d':P(e,e),'s':S(e,e),'t':P(e,P(e,e)),'c':S(e,S(e,e))}
T['q']=S(T['d'],T['d']); T['p']=P(T['s'],T['s']); T['r']=S(T['s'],T['d']); T['o']=P(T['s'],T['d'])
T['es']=P(T['e'],T['s']); T['ed']=S(T['e'],T['d'])
def Zq(n,edges,ax):
    cur={tuple(range(n)):1}
    for u,v,t in edges:
        w0,w1=T[t][ax]; new={}
        for p,x in cur.items():
            if p[u]==p[v]: new[p]=new.get(p,0)+x*(w0+w1)
            else:
                if w0: new[p]=new.get(p,0)+x*w0
                if w1:
                    a,b=p[u],p[v]; r=canon([a if z==b else z for z in p]); new[r]=new.get(r,0)+x*w1
        cur=new
    return sum(x*(-1)**(max(p)+1) for p,x in cur.items())
def A(n,ed): return (-1)**(n+sum(1 for x in ed if 0))*Zq(n,ed,0)*sgn(ed)
def sgn(ed): # internal vertices of gadgets contribute (-1)
    s=1
    for _,_,t in ed: s*=INT[t]
    return s
INT={'e':1,'d':1,'s':-1,'t':1,'c':1,'q':-1,'p':1,'r':1,'o':-1,'es':-1,'ed':-1}
def C(n,ed): return -Zq(n,ed,1)
@functools.lru_cache(None)
def Agens(k):
    pr=list(itertools.combinations(range(k),2)); out=[]
    for m in range(1<<len(pr)):
        E=[(u,v,'e') for i,(u,v) in enumerate(pr) if m>>i&1]
        lab=list(range(k))
        for u,v,_ in E:
            a,b=lab[u],lab[v]; lab=[a if z==b else z for z in lab]
        out.append(tuple(E))
    return out
@functools.lru_cache(None)
def steiner(m):
    "trees on blocks 0..m-1 plus unlabelled Steiner vertices m.. of degree>=3"
    out=set();res=[]
    for st in range(0,max(0,m-2)+1):
        n=m+st; pr=list(itertools.combinations(range(n),2))
        for E in itertools.combinations(pr,n-1):
            d=[0]*n
            for u,v in E: d[u]+=1;d[v]+=1
            if any(d[x]<3 for x in range(m,n)): continue
            lab=list(range(n))
            for u,v in E:
                a,b=lab[u],lab[v]; lab=[a if z==b else z for z in lab]
            if len(set(lab))>1: continue
            key=min(tuple(sorted(tuple(sorted((x if x<m else m+q[x-m]) for x in e)) for e in E)) for q in itertools.permutations(range(st)))
            if (st,key) not in out: out.add((st,key)); res.append((n,tuple((u,v,'e') for u,v in E)))
    return res
@functools.lru_cache(None)
def Cgens(k):
    return [(p,n,E) for p in parts(k) for n,E in steiner(max(p)+1)]
def vecs(k,n,ed,idp=None):
    """idp: optional partition of the terminals identified in the replacement (internal vertices then follow)"""
    q=idp or tuple(range(k)); b=max(q)+1
    h=lambda x:q[x] if x<k else b+x-k
    a=[]
    for J in Agens(k):
        E=[(h(u),h(v),t) for u,v,t in list(J)+ed]
        a.append(0 if any(u==v for u,v,_ in E) else A(b+n-k,E))
    c=[]
    for p0,m0,Tr in Cgens(k):
        lab=list(p0)+[100+x for x in range(m0-max(p0)-1)]
        # glue classes of p0 and q
        lab=list(range(k)); 
        for w in (p0,q):
            for x in range(k):
                y=w.index(w[x])
                if lab[x]!=lab[y]: r1,r2=lab[y],lab[x]; lab=[r1 if z==r2 else z for z in lab]
        g0=canon(lab); m1=max(g0)+1; st=m0-(max(p0)+1)
        fb=[g0[p0.index(j)] for j in range(max(p0)+1)]+[m1+j for j in range(st)]
        E=[(fb[u],fb[v],t) for u,v,t in Tr]+[((g0[u] if u<k else m1+st+u-k),(g0[v] if v<k else m1+st+v-k),t) for u,v,t in ed]
        c.append(C(m1+st+n-k,E)); continue
        m=0;f=None
    return np.array(a,float),np.array(c,float)
def logtau(k,n,ed,g,idp=None):
    if idp:
        b=max(idp)+1;h=lambda x:idp[x] if x<k else b+x-k
        L=np.zeros((b+n-k,)*2);f=1.0
        E=[(h(u),h(v),w) for (u,v),w in zip(itertools.combinations(range(k),2),g)]
        for u,v,t in ed:
            o,i=T[t][2];f*=o;E.append((h(u),h(v),i/o))
        for u,v,w in E:
            if u!=v: L[u,u]+=w;L[v,v]+=w;L[u,v]-=w;L[v,u]-=w
        return f*np.linalg.det(L[1:,1:]) if len(L)>1 else f
    L=np.zeros((n,n));f=1.0
    def add(u,v,w):
        L[u,u]+=w;L[v,v]+=w;L[u,v]-=w;L[v,u]-=w
    for (u,v),w in zip(itertools.combinations(range(k),2),g): add(u,v,w)
    for u,v,t in ed:
        o,i=T[t][2]; f*=o
        if u!=v: add(u,v,i/o)
    return f*np.linalg.det(L[1:,1:]) if n>1 else f
def pin(k,n,ed,g):
    "P(tree uses edge as connected) for each piece edge"
    L=np.zeros((n,n))
    def add(u,v,w):
        L[u,u]+=w;L[v,v]+=w;L[u,v]-=w;L[v,u]-=w
    for (u,v),w in zip(itertools.combinations(range(k),2),g): add(u,v,w)
    for u,v,t in ed: add(u,v,T[t][2][1]/T[t][2][0])
    R=np.linalg.pinv(L)
    return [T[t][2][1]/T[t][2][0]*(R[u,u]+R[v,v]-2*R[u,v]) for u,v,t in ed]
def minC(aW,cW,tW,al,cl,tl,it=30,tol=1e-6):
    """min C_W with A_W=1*tW, s.t. A_i C_i>=t_i^2"""
    al=np.asarray(al);cl=np.asarray(cl);tl=np.asarray(tl)/tW
    na,nc=al.shape[1],cl.shape[1]; rows=[];rhs=[]
    for s in (.3,.6,1,1.7,3):
        rows.append(np.hstack([-s*al,-cl/s]));rhs.append(-2*tl)
    for _ in range(it):
        r=linprog(np.r_[np.zeros(na),cW],A_ub=np.vstack(rows),b_ub=np.concatenate(rhs),A_eq=[np.r_[aW,np.zeros(nc)]],b_eq=[1.0],method='highs')
        if r.status!=0: return 1e9 if r.status==2 else float('nan')
        x=r.x;Ai=al @ x[:na];Ci=cl @ x[na:]
        viol=Ai*Ci<tl*tl*(1-tol)
        if not viol.any() or r.fun>1.02: return r.fun
        s=np.sqrt(np.maximum(Ci[viol],1e-9)/np.maximum(Ai[viol],1e-9))[:,None]
        rows.append(np.hstack([-s*al[viol],-cl[viol]/s]));rhs.append(-2*tl[viol])
    return r.fun
if __name__=='__main__':
    # sanity: A,C of triangle, digon, path types closing on terminals
    print('digon',A(2,[(0,1,'d')]),C(2,[(0,1,'d')]),'C4 as s+s',A(2,[(0,1,'s'),(0,1,'s')]),C(2,[(0,1,'s'),(0,1,'s')]))
    print('q closed by edge',A(2,[(0,1,'q'),(0,1,'e')]),C(2,[(0,1,'q'),(0,1,'e')]))
    # two-terminal survival ranges
    reps=[]
    for n in (2,):
        types=list(T)
        for r in range(0,4):
            for comb in itertools.combinations_with_replacement(types,r):
                sz=sum(T[t][3] for t in comb)
                if sz<=4: reps.append((n,[(0,1,t) for t in comb],sz))
    reps=[(n,ed,s) for n,ed,s in reps]
    V=[(vecs(2,n,ed),ed,s) for n,ed,s in reps]
    IDV=vecs(2,2,[],(0,0)); print(Agens(2),Cgens(2),IDV)
    # identification of terminals also a replacement
    ida=np.array([0.0 if J else 1.0 for J in Agens(2)])
    ident=None
    for w in ('d','s','t','c','q','p','r','o','es','ed'):
        W=[(0,1,w)];aW,cW=vecs(2,2,W);sz=T[w][3]; ok=[]
        for lt in np.linspace(-3,3,121):
            t=np.exp(lt) # conductance g of exterior
            sel=[(v,ed) for v,ed,s in V if s<=sz and ed!=W]
            al=[v[0] for v,_ in sel];cl=[v[1] for v,_ in sel];tl=[logtau(2,2,ed,[t]) for _,ed in sel]
            al.append(IDV[0]);cl.append(IDV[1]);tl.append(logtau(2,2,[],[t],(0,0)))
            m=minC(aW,cW,logtau(2,2,W,[t]),al,cl,tl)
            if m<=1+1e-7: ok.append(pin(2,2,W,[t])[0])
        print(w,'size',sz,'survives for p_in in',(round(min(ok),3),round(max(ok),3)) if ok else 'REDUCIBLE')
