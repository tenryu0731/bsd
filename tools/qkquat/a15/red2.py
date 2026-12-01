# robust reduction of the Gal(H/Q)-orbit of phi_E(CM points, disc D) mod ell, multiplicity-aware pairing.
import cypari2, sys, math, itertools
from collections import Counter
from cm import points, pari
from red import recog_poly, ffstuff
FUNCS=[('y',lambda x,y:y),('x+y',lambda x,y:x+y),('x+2y',lambda x,y:x+2*y),('x+3y',lambda x,y:x+3*y)]
def reduce_orbit(ainv, N, D, ell, p, k, prec, verbose=False):
    pts=[]
    for sg in (1,-1):
        E,res,M=points(ainv,N,D,prec,sg)
        pts+=[P for f,P in res]
    if any(len(P)==1 for P in pts): return None, {'torsion':True}
    xs=[P[0] for P in pts]; ys=[P[1] for P in pts]
    a,Ef,dlog=ffstuff(ainv,ell,p,k)
    info={}
    def ffroots(vals,name):
        Q,err=recog_poly(vals,prec); info['err_'+name]=float(err)
        Fz=Q/pari.content(Q); Fb=pari.lift(Fz*pari.Mod(1,ell))
        ninf=int(pari.poldegree(Fz))-(int(pari.poldegree(Fb)) if Fb!=0 else -1)
        rts=[]
        if Fb!=0 and int(pari.poldegree(Fb))>0:
            F=pari.factor(Fb*a**0)
            for i in range(len(F[0])):
                f=F[0][i]; assert pari.poldegree(f)==1
                rts+=[str(-pari.polcoef(f,0)/pari.polcoef(f,1))]*int(F[1][i])
        return Counter(rts), ninf
    X,ninf=ffroots(xs,'x')
    T={}
    for nm,f in FUNCS:
        T[nm]=ffroots([f(x,y) for x,y in zip(xs,ys)],nm)
    a1,a2,a3,a4,a6=ainv
    Y=pari('y')
    cands={}
    for xs_,m in X.items():
        xb=pari(xs_)
        xb=pari.subst(pari(xs_),'a',a)
        f=Y**2+(a1*xb+a3)*Y-(xb**3+a2*xb**2+a4*xb+a6)
        F=pari.factor(f*a**0); cs=[]
        for i in range(len(F[0])): cs.append(-pari.polcoef(F[0][i],0)/pari.polcoef(F[0][i],1))
        cs=list({str(c):c for c in cs}.values())
        cands[xs_]=(xb,cs,m)
    keys=list(cands)
    sols=[]
    choices=[]
    for kx in keys:
        xb,cs,m=cands[kx]
        if len(cs)==1: choices.append([[(xb,cs[0])]*m])
        else: choices.append([[(xb,cs[0])]*j+[(xb,cs[1])]*(m-j) for j in range(m+1)])
    for combo in itertools.product(*choices):
        P=[pt for grp in combo for pt in grp]
        ok=True
        for nm,f in FUNCS:
            cnt=Counter(str(f(x,y)) for x,y in P)
            if cnt!=T[nm][0]: ok=False; break
        if ok: sols.append(P)
    vs=set()
    for P in sols:
        vs.add(tuple(sorted(dlog([x,y]) for x,y in P)+[0]*ninf))
    info['nsol']=len(sols); info['ninf']=ninf
    return [list(v) for v in vs], info
if __name__=="__main__":
    ainv=eval(sys.argv[1]); N=int(sys.argv[2]); ell=int(sys.argv[3]); p=int(sys.argv[4]); k=int(sys.argv[5]); prec=int(sys.argv[6])
    for D in map(int,sys.argv[7:]):
        v,o=reduce_orbit(ainv,N,D,ell,p,k,prec)
        print("D",D,"h",int(pari.qfbclassno(D)),"multisets",v,o,flush=True)
