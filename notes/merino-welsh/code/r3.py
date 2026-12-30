from conf import *
if __name__=='__main__':
    t=time.time(); done=[]
    J=[(''.join(w),20) for k in(3,4) for w in itertools.combinations_with_replacement('dsqp',k)]
    J+=[(f'{a}-{m}-{b}',a,m,b,30) for m in 'dsq' for a,b in itertools.combinations_with_replacement(['dd','ds','dq','qq'],2) if all(''.join(sorted(x+m)) in('ddd','dds','ddq','dqq') for x in(a,b))]
    J+=[(w,60) for w in('dssss','ddsss','dsssq','dsssp','ssssq','ddssp')]
    J=sorted(J,key=lambda x:-x[-1]); print(len(J))
    KNOWN=['ddd','dds','ddq','dqq','ddds','ddss','dssq','dssss','ddsss','dd-d-dd','dd-d-dq','dd-d-ds']
    with mp.Pool(15) as p:
        L=[]
        for r in p.imap_unordered(job,J,chunksize=1):
            L.append(r)
            if r[1]!='REDUCIBLE': print(*r,round(time.time()-t),flush=True)
    print('REDUCIBLE',sorted(r[0] for r in L if r[1]=='REDUCIBLE'),round(time.time()-t))
    bad=[r[0] for r in L if r[0] in KNOWN and r[1]=='REDUCIBLE']; print('REGRESSION', 'FAIL '+str(bad) if bad else 'ok: no known survivor called reducible')
