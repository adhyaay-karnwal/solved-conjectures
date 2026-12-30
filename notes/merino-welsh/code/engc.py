from price import *
import ctypes
_L=ctypes.CDLL(os.path.abspath('fast.so')); _dp=ctypes.POINTER(ctypes.c_double); _cur=[None]
def _d(a): return a.ctypes.data_as(_dp)
def setk(k):
    if _cur[0]!=k:
        lab=np.array(parts(k),np.int32); _L.init(k,len(lab),lab.ctypes.data_as(ctypes.POINTER(ctypes.c_int))); _cur[0]=k
def tgv(k,lg):
    setk(k); t=np.zeros(len(parts(k))); lg=np.ascontiguousarray(lg,float); _L.tgc(_d(lg),_d(t)); return t
class CfgC(CfgP):
    def minimise(s,T_=50,thr=None,seed=0,verbose=False,rounds=25,per=60,ne=12,tolv=1e-5):
        setk(s.k); npr=s.k*(s.k-1)//2; t0=time.time(); it=0; el=getattr(s,'elite',None)
        if el is None: el=np.full((ne,npr),99.0)
        cs=np.zeros(2); fb=v=None; p=None
        while time.time()-t0<T_:
            C=np.ascontiguousarray(np.array(s.cuts)); first=it==0
            for tr in range(6):
                _L.search(len(C),_d(C),_d(np.ascontiguousarray(s.tW)),_d(np.ascontiguousarray(s.ch)),_d(el),ne,3000 if (first or tr) else 300,(rounds*3 if (first or tr) else rounds),per,ctypes.c_uint64(seed*1000003+it*17+tr),ctypes.c_double(-3.5),ctypes.c_double(2.5),_d(cs))
                if cs[1]>-1e-5: break
                el=np.full((ne,npr),99.0) if tr>=1 else el
            fb,pb=float(cs[0]),float(cs[1])
            assert np.isfinite(fb) and np.isfinite(pb)
            if pb<-1e-5: return dict(res='REDUCIBLE',it=it,time=time.time()-t0,cuts=len(s.cuts))
            b=el[0].copy(); s.elite=el; t=tgv(s.k,b); v,cut=s.lp(t); it+=1; p=[float(t @ x/(t @ s.tW)) for x in s.pe]
            if verbose: print(it,round(fb,4),v,np.round(p,3),flush=True)
            if v!=v or cut is None: return dict(res='LPFAIL',v=v,it=it,charge=fb,g=np.exp(b),p=np.round(p,4))
            if v<=1+tolv: return dict(res='SURVIVES',charge=fb,p=np.round(p,4),g=np.exp(b),v=v,it=it)
            if thr is not None and fb>thr: return dict(res='OK>=thr',charge=fb,it=it)
            s.cuts.append(cut/max(1e-9,np.abs(cut).max()))
        return dict(res='TIME',charge_lower=fb,v=v,p=np.round(p,4) if p else None,g=np.exp(b),it=it)
def tgv0(k,lg):
    t=tgv(k,lg); return t/t.sum()
def tgrad(k,lg,h=1e-5):
    return tgv0(k,lg),np.array([(tgv0(k,lg+h*e_)-tgv0(k,lg-h*e_))/(2*h) for e_ in np.eye(len(lg))])
def slp(s,lg,mode,it=60,D=.5,K=60.0,tol=1e-9):
    """trust-region SLP. 'feas': minimise the maximal cut violation; 'ch': charge + K*violation"""
    C=np.array(s.cuts); k=s.k; n=len(lg); ch=mode=='ch'
    def ev(x):
        t=tgv0(k,x); w=t @ s.tW; q=C @ t/w; return (float(t @ s.ch/w),max(0.0,-q.min())) if ch else (0.0,-q.min())
    f=ev(lg); m=f[0]+K*f[1]
    for _ in range(it):
        t,G=tgrad(k,lg); w=t @ s.tW; gw=G @ s.tW; q=C @ t/w; J=(G @ C.T)/w-np.outer(gw,q)/w
        near=np.where(q<q.min()+.4)[0]; c0=(t @ s.ch)/w; gc=(G @ s.ch)/w-gw*c0/w if ch else np.zeros(n)
        r=linprog(np.r_[gc,K],A_ub=np.hstack([-J[:,near].T,-np.ones((len(near),1))]),b_ub=q[near],bounds=[(max(-D,-12-x),min(D,6-x)) for x in lg]+[(0 if ch else None,None)],method='highs')
        if r.status: D*=.5; continue
        x=lg+r.x[:n]; f2=ev(x); m2=f2[0]+K*f2[1]
        if m2<m-1e-12:
            gain=m-m2; lg,f,m=x,f2,m2; D=min(1.0,D*1.6)
            if gain<tol: break
        else: D*=.35
        if D<1e-7 or (not ch and f[1]<-1e-7): break
    return lg,f
class CfgS(CfgC):
    """REDUCIBLE is returned only if no start reaches a point satisfying all (valid) cuts."""
    VT=1e-5
    def minimise(s,T_=50,thr=None,seed=0,verbose=False,ns=40,tolv=6e-5):
        setk(s.k); npr=s.k*(s.k-1)//2; t0=time.time(); it=0; rng=np.random.default_rng(seed); s.good=getattr(s,'good',[]); s.anch=getattr(s,'anch',[]); fb=p=b=v=None; VT=s.VT
        def tryp(x,cand,feas=True):
            if feas:
                x,f=slp(s,x,'feas',50)
                if f[1]>=0: return False
                s.anch=(s.anch+[x])[-8:]
            for K in (300.,5000.):
                y,f=slp(s,x,'ch',40,.25,K)
                if f[1]<VT: cand.append((f[0],y)); return True
            if feas: # x itself is feasible: use it
                t=tgv0(s.k,x); cand.append((float(t @ s.ch/(t @ s.tW)),x)); return True
            return False
        while time.time()-t0<T_:
            cand=[]
            for x in s.good[-4:]: tryp(x,cand,False)
            if not cand or it%25==0:
                for x in list(s.good[-4:])+list(s.anch[-8:]):
                    tryp(x,cand)
                    if len(cand)>=3: break
                n=0
                while (not cand and n<3*ns) or (it%25==0 and n<8):
                    n+=1; tryp(np.full(npr,rng.uniform(-2.5,1))+rng.normal(size=npr)*rng.uniform(0,1),cand)
                    if time.time()-t0>T_: break
            if not cand:
                if time.time()-t0>T_: break
                return dict(res='REDUCIBLE',it=it,time=time.time()-t0,cuts=len(s.cuts))
            cand.sort(key=lambda z:z[0]); fb,b=cand[0]; t=tgv(s.k,b); v,cut=s.lp(t); it+=1; p=[float(t @ x/(t @ s.tW)) for x in s.pe]
            s.good=[y for _,y in cand[:4]][::-1]
            if verbose: print(it,round(fb,5),v,np.round(p,3),len(cand),flush=True)
            if v!=v or cut is None: return dict(res='LPFAIL',v=v,it=it,charge=fb,g=np.exp(b),p=np.round(p,4))
            if v<=1+tolv: return dict(res='SURVIVES',charge=fb,p=np.round(p,4),g=np.exp(b),v=v,it=it)
            if thr is not None and fb>thr: return dict(res='OK>=thr',charge=fb,it=it)
            s.cuts.append(cut/max(1e-9,np.abs(cut).max()))
        return dict(res='TIME',charge_lower=fb,v=v,p=np.round(p,4) if p else None,g=np.exp(b) if b is not None else None,it=it)
