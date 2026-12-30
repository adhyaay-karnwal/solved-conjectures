from eng5 import *
# all 2-terminal gadgets: parallel/series combos of surviving types -> which survive
red.T.update({}); base=['d','s','q','p']
def add(name,g,i): T[name]=g; INT[name]=i
for a,b in itertools.combinations_with_replacement(base,2):
    add('P'+a+b,red.P(T[a],T[b]),INT[a]*INT[b]); add('S'+a+b,red.S(T[a],T[b]),-INT[a]*INT[b])
MA,MC,TR=mats(2)
def fam(mx):
    ty=['e','d','s','q','p','t','c','es','ed','r','o']; R=[]
    for r in range(0,3):
        for c in itertools.combinations_with_replacement(ty,r):
            E=[(0,1,t) for t in c]
            if size(E)<=mx: R.append((E,None))
    R.append(([],(0,0))); return R
for nm in base+[x for x in T if len(x)==3]:
    W=[(0,1,nm)]; v=pvec(2,2,W); ok=[]
    F=[(pvec(2,2,E,q)) for E,q in fam(min(8,T[nm][3]))]; F=[f for f in F if key(2,f)!=key(2,v)]
    for lt in np.linspace(-2.5,2.5,401):
        t=tg(2,np.array([[lt]]))[0]; tv=lambda x: float(t @ (TR @ np.array(x,float)))
        m=red.minC(MA @ np.array(v[0],float),MC @ np.array(v[1],float),tv(v[2]),[MA @ np.array(f[0],float) for f in F],[MC @ np.array(f[1],float) for f in F],[tv(f[2]) for f in F])
        if m<=1+1e-7: ok.append(red.pin(2,2,W,[np.exp(lt)])[0])
    print(nm,T[nm][3],(round(float(min(ok)),4),round(float(max(ok)),4)) if ok else 'REDUCIBLE',flush=True)
