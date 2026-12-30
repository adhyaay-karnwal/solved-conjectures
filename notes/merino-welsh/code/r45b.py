from conf import *
def rest(w,m): l=list(w); l.remove(m); return ''.join(l)
if __name__=='__main__':
    t=time.time(); J=[]
    for a in ['ddd','dds','ddq','dqq']:
        for b in ['ddds','ddss','dssq']:
            for m in sorted(set(a)&set(b)): J.append((f'{rest(a,m)}-{m}-{rest(b,m)}',rest(a,m),m,rest(b,m),95))
    print(len(J))
    with mp.Pool(len(J)) as p:
        for r in p.imap_unordered(job,J,chunksize=1): print(*r,round(time.time()-t),flush=True)
