from eng5 import *
from multiprocessing import Pool
ST=['ddd','dds','ddq','dqq','ddds','ddss','dssq']
def mk(w):
    k,n,W=star(w); return Cfg(k,n,W,[.5]*k,maxsz=min(10,size(W))) if k<=4 else Cfg5(k,n,W,[.5]*k,8)
CF={}
def orac(a):
    w,obj,off,T_=a
    if w not in CF:
        CF[w]=mk(w)
    c=CF[w]
    if os.path.exists(f'cuts_{w}.npy'):
        z=np.load(f'cuts_{w}.npy'); 
        if len(z)>len(c.cuts): c.cuts=list(z)
    c.ch=sum(o*p for o,p in zip(obj,c.pe)); r=c.minimise(T_); np.save(f'cuts_{w}.npy',np.array(c.cuts)); 
    p=r.get('p'); return w,r['res'],(r.get('charge',r.get('charge_lower',9))+off),p
if __name__=='__main__':
    t0=time.time(); ET='dsqp'
    # variables h[w,t]=(a,b): transfer INTO vertex w along edge type t = a + b*(p-mid)
    mid={'d':.70,'s':.29,'q':.51,'p':.47}; V=[(w,t) for w in ST for t in sorted(set(w))]; ix={v:2*i for i,v in enumerate(V)}; N=2*len(V)+1
    forb={('s','dds','dds'),('d','dds','dds'),('d','dds','dqq'),('d','ddq','dqq'),('d','dqq','dqq'),('d','ddd','dqq')}|{('q',a,b) for a in('ddq','dqq') for b in('ddq','dqq')}|{('d',a,'dssq') for a in('dds','ddq','dqq')}|{('s','dds','dssq'),('q','ddq','dssq'),('q','dqq','dssq'),('s','dds','ddds'),('d','dqq','ddds')}
    pts={w:[] for w in ST}
    base=[]; bb=[]
    for t in ET:
        L=[w for w in ST if t in w]
        for a,b in itertools.combinations_with_replacement(L,2):
            if (t,a,b) in forb or (t,b,a) in forb: continue
            for p in WIN[t]:
                r=np.zeros(N); 
                for w in(a,b): r[ix[w,t]]+=1; r[ix[w,t]+1]+=p-mid[t]
                base.append(r); bb.append(0)
    P=Pool(7); obj={w:[.5]*len(w) for w in ST}; off={w:0 for w in ST}; first=True
    while time.time()-t0<95:
        R=P.map(orac,[(w,obj[w],off[w],25 if first else 6) for w in ST],chunksize=1); first=False
        val={w:v for w,_,v,_ in R}
        for w,res,v,p in R:
            if p is not None: pts[w].append(np.array(p,float))
        A=list(base);B=list(bb)
        for w in ST:
            for p in pts[w]:
                r=np.zeros(N); r[-1]=1   # 1+eps <= sum p/2 + h
                for t,x in zip(w,p): r[ix[w,t]]-=1; r[ix[w,t]+1]-=x-mid[t]
                A.append(r);B.append(sum(p)/2-1)
        s=linprog(np.r_[np.zeros(N-1),-1],A_ub=np.array(A),b_ub=B,bounds=[(-2,2)]*(N-1)+[(None,1)],method='highs'); x=s.x
        print(round(time.time()-t0),'LP eps',round(x[-1],5),'worst oracle',round(min(val.values())-1,5),{w:round(v,3) for w,v in val.items()},flush=True)
        if min(val.values())-1>x[-1]-1e-3 and len(pts['ddd'])>1: break
        for w in ST: obj[w]=[.5+x[ix[w,t]+1] for t in w]; off[w]=sum(x[ix[w,t]]-x[ix[w,t]+1]*mid[t] for t in w)
    mu=-s.ineqlin.marginals; print('tight patterns:'); j=len(base)
    for w in ST:
        for p in pts[w]:
            if mu[j]>1e-4: print(' ',w,round(mu[j],3),np.round(p,3))
            j+=1
    print({k:(round(x[i],3),round(x[i+1],2)) for k,i in ix.items()})
