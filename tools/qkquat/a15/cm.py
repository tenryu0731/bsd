# A-15: CM points phi_E(tau) on X_0(N) for disc D (Heegner for N), algebraic recognition over Q,
# reduction mod ell (ell inert in Q(sqrt D)) -> multiset of classes in E(F_{ell^2})/p^k.
import cypari2, sys, math, json
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
def heegner_forms(N, D, B0):
    """one form [A,B,C] (N|A, B = B0 mod 2N) per SL2(Z)-class, minimal A."""
    h=int(pari.qfbclassno(D)); found={}
    a=1
    while len(found)<h:
        A=N*a
        for B in range(B0 % (2*N), 2*A, 2*N):
            for BB in (B, B-2*A):   # B mod 2A representatives
                pass
            if (B*B-D) % (4*A): continue
            C=(B*B-D)//(4*A)
            key=str(pari.qfbred(pari.Qfb(A,B,C)))
            if key not in found: found[key]=(A,B,C)
        a+=1
        if a>10**6: raise RuntimeError
    return list(found.values())
def points(ainv, N, D, prec, sign=1):
    pari.set_real_precision(prec)
    E=pari.ellinit(ainv)
    B0=next(b for b in range(2*N) if (b*b-D)%(4*N)==0)
    B0=(sign*B0) % (2*N)
    F=heegner_forms(N,D,B0)
    Amax=max(f[0] for f in F)
    y=math.sqrt(-D)/(2*Amax)
    M=int(prec*math.log(10)/(2*math.pi*y))+50
    an=pari.ellan(E,M)
    res=[]
    for (A,B,C) in F:
        q=pari('(A,B,D)->exp(2*Pi*I*(-B+sqrt(D))/(2*A))')(A,B,D)
        z=pari(0); qn=pari(1)
        # Horner in GP for speed
        z=pari('(an,q,M)->my(s=0.);forstep(n=M,1,-1,s=(s+an[n]/n)*q);s')(an,q,M)
        P=pari.ellztopoint(E,z)
        res.append(((A,B,C),P))
    return E,res,M
if __name__=="__main__":
    ainv=eval(sys.argv[1]); N=int(sys.argv[2]); D=int(sys.argv[3]); prec=int(sys.argv[4])
    E,res,M=points(ainv,N,D,prec)
    print("terms",M)
    for f,P in res: print(f, pari.precision(P[0],20) if len(P)>1 else P)
