from engc import *
import multiprocessing as mp
def minors(k,n,W,ty=('d','s')):
    "every edge deleted / contracted / retyped; yields (n',E,q) with terminals kept"
    out=set()
    for ch in itertools.product((None,'C')+ty,repeat=len(W)):
        lab=list(range(n))
        for (u,v,_),c in zip(W,ch):
            if c=='C':
                a,b=lab[u],lab[v]; lo,hi=min(a,b),max(a,b); lab=[lo if z==hi else z for z in lab]
        E=[];bad=False
        for (u,v,_),c in zip(W,ch):
            if c in(None,'C'): 
                continue
            a,b=lab[u],lab[v]
            if a==b:
                if c in('e','d'): bad=True;break
                continue
            E.append((min(a,b),max(a,b),c))
        if bad: continue
        # terminals partition
        q=canon(lab[:k]); rep={}
        for i in range(k): rep.setdefault(lab[i],i)
        ints=[]; 
        for u,v,_ in E:
            for x in(u,v):
                if x not in rep and x not in ints: ints.append(x)
        m={x:k+i for i,x in enumerate(ints)}; m.update(rep)
        deg={}
        for u,v,_ in E: deg[u]=deg.get(u,0)+1;deg[v]=deg.get(v,0)+1
        out.add((k+len(ints),tuple(sorted((min(m[u],m[v]),max(m[u],m[v]),t) for u,v,t in E)),None if max(q)==k-1 else q))
    return out
class Conf(CfgS):
    def __init__(s,name,k,n,W,charge,base=(8,2),mty=('d','s')):
        s.name=name
        Cfg5.__init__(s,k,n,W,charge,*base); sz=size(W); TR=M(k)[2]
        have=set(map(tuple,np.hstack([s.pA,s.pC]).tolist())); A_,C_,T_,I=[],[],[],[]
        for n2,E,q in minors(k,n,W,mty):
            if size(E)>sz: continue
            v=pvec(k,n2,list(E),q); kk=tuple(map(float,v[0]+v[1]))
            if kk in have or (v[0]==list(s.wA) and v[1]==list(s.wC)): continue
            if (s.MA @ np.array(v[0],float)).max()<=0 or (s.MC @ np.array(v[1],float)).max()<=0: continue
            have.add(kk); A_.append(v[0]);C_.append(v[1]);T_.append(np.array(v[2],float) @ TR.T); I.append((n2,list(E),q))
        if A_:
            s.pA=np.vstack([s.pA,np.array(A_,float)]);s.pC=np.vstack([s.pC,np.array(C_,float)]);s.tl=np.vstack([s.tl,np.array(T_)])
            s.items=list(s.items)+I
    def save(s): pickle.dump(s,open(f'st5/{s.name}.pkl','wb'))
def load(name): return pickle.load(open(f'st5/{name}.pkl','rb')) if os.path.exists(f'st5/{name}.pkl') else None
def full(c,T_,pt=1.5,seed=0):
    t0=time.time(); rng=random.Random(seed); h=[]; r=None
    while time.time()-t0<T_:
        r=c.minimise(max(1,T_-(time.time()-t0))); h.append(round(r.get('charge',r.get('charge_lower',0)) or 0,4))
        if r['res']!='SURVIVES': break
        g=np.maximum(np.array(r['g'],float),1e-9); t=tgv(c.k,np.log(g))
        if not c.price(t,pt,rng) and not c.price(t,2*pt,rng): r['final']=True; break
    r['hist']=(h[0],h[-1],len(h)); return r
def mkstar(w): k,n,W=star(w); return Conf(w,k,n,W,[.5]*k,{3:(10,3),4:(10,3),5:(8,2),6:(6,1)}[k],('d','s','q') if k<5 else ('d','s'))
def mkpair(a,m,b):
    k=len(a)+len(b); W=[(i,k,t) for i,t in enumerate(a)]+[(k,k+1,m)]+[(len(a)+i,k+1,t) for i,t in enumerate(b)]
    return Conf(f'{a}-{m}-{b}',k,k+2,W,[.5]*len(a)+[1]+[.5]*len(b),{4:(10,3),5:(8,2),6:(6,1)}[k])
def job(x):
    t=time.time(); c=load(x[0]) or (mkstar(x[0]) if len(x)==2 else mkpair(*x[1:4])); r=full(c,x[-1]); c.save()
    return x[0],r['res'],r.get('final'),r['hist'],(np.round(r['p'],3).tolist() if r.get('p') is not None else None),len(c.pA),round(time.time()-t)
def run(J,np_=12):
    with mp.Pool(np_) as p:
        for r in p.imap_unordered(job,J,chunksize=1): print(*r,flush=True)
if __name__=='__main__':
    run([(w,50) for w in ['dssss','dsssq','dsssp','ddsss','ddsssq'[:5],'ddss','dssq','ddq','dqq','dds','ddd','ddds']])
