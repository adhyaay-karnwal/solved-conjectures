from vmin import *
if __name__=='__main__':
    J=[(x,3,50) for x in ['dd-q-dq','dq-q-dq','dd-d-qq','ds-d-qq','dq-d-qq','qq-d-qq','dddd','dsss','ddsq','dddq','ssss','dss','ddp','dsq','qqq']]
    with mp.Pool(15) as p:
        for r in p.imap_unordered(vmin,J,chunksize=1): print(*r[:4],r[5],r[-1][:2],flush=True)
