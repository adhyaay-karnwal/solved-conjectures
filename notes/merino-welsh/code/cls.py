from bethe_test import *
from collections import Counter
OK={'ddd','dds','ddq','dqq','ddds','ddss','dssq','dssss','ddsss','dsssq'}
def job(seed):
    r=random.Random(seed+100); t0=time.time(); n_=0; bad=[]; mn=(9,); sm=(9,)
    while time.time()-t0<45:
        n=r.randint(2,8); want=[r.choice(['ddd','dds','dds','ddq','dqq','ddds','ddss','dssq','dssss','ddsss','dsssq']) for _ in range(n)]
        E=[];ok=True
        for t in 'dsq':
            st=[v for v,w in enumerate(want) for _ in range(w.count(t))]
            if len(st)%2: ok=False;break
            r.shuffle(st); E+=[(st[i],st[i+1],t) for i in range(0,len(st),2)]
        if not ok or any(u==v for u,v,_ in E): continue
        g=rho(n,E)
        if g is None: continue
        b=bethe(n,E); n_+=1; lr=math.log(g[0]); lb=b[0]+b[1]-2*b[2]; q=lr-lb
        if q<mn[0]: mn=(q,lr,lb,want,E)
        if lb/n<sm[0]: sm=(lb/n,n,want)
        if q<-1e-9: bad.append((q,tuple(sorted(want)),len({(min(u,v),max(u,v)) for u,v,_ in E})==len(E)))
    return n_,bad,mn,sm
if __name__=='__main__':
    with Pool(12) as p: R=p.map(job,range(12))
    B=[x for r in R for x in r[1]]; print('surviving-type graphs tested',sum(r[0] for r in R),'violations of rho>=rho_tree',len(B),'of which simple cores',sum(x[2] for x in B)); print('min',min((r[2] for r in R),key=lambda z:z[0])); print(sorted(B)[:3])
    print('least tree value per core vertex',min(r[3] for r in R))
