from conf import *
if __name__=='__main__':
    J=[(w,85) for w in('dsss','ddsq','ddsp','dddp','ddds','ddss')]+[(f'{a}-{m}-{b}',a,m,b,85) for a,m,b in(('ds','d','ds'),('qq','d','qq'),('dd','s','dd'))]
    with mp.Pool(len(J)) as p:
        for r in p.imap_unordered(job,J,chunksize=1): print(*r,flush=True)
