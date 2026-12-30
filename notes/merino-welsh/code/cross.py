from vmin import *
if __name__=='__main__':
    J=[(x,2,65) for x in ['dq-q-dss','qq-d-dds','qq-d-ssq','dq-d-ssq','ds-d-ssq','dd-s-dsq','dd-q-dss','dd-s-ddd','dd-q-dd','ds-d-ds','dd-s-dd','ddq3','dds-ddq-dds','dds-ddd-dds','ddd3']]
    with mp.Pool(15) as p:
        for r in p.imap_unordered(vmin,J,chunksize=1): print(*r,flush=True)
