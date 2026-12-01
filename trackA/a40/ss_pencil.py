"""A-40 stage 2: supersingular D_p-valued heights as a rank-one pencil (falsification test).

Predictions recorded BEFORE running (2026-12-01 17:58Z):
 (P1) For every (E,p) tested, PARI's second height component is exactly -log(P_i)log(P_j)
      (rank one), to the working precision.  Expect 100%.
 (P2) PARI's D_p-valued regulator [R1,R2] equals (det A, d/dt det(A + tB)) up to one fixed
      sign/ordering convention, the same for all (E,p) (Stein-Wuthrich Lemma 4.2 proof).  90%.
 (P3) R != 0 for every rank-2/3 case (AS-32 holds numerically).  Expect 100%.
 (P4) The fine-regulator coordinate (the coefficient of t) is also nonzero in every case.  90%.
 (P5) The bad slope t* = -det A / c1 is in Q_p (trivially), hence never an eigen-slope
      (eigen-slopes are not in Q_p because X^2 - a_p X + p is irreducible over Q_p).
Numbers are not proofs: small sample, finite p-adic precision, no independent check
other than the internal consistency of the pencil.
"""
import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
N = 10
curves = {
 "389a1": [0,1,1,-2,0], "433a1": [1,0,0,0,1], "446d1": [1,-1,0,-4,4],
 "563a1": [1,1,1,-15,16], "571b1": [0,1,1,-2,-1], "643a1": [1,0,0,-4,3],
 "655a1": [1,-1,1,-1,2], "664a1": [0,1,0,-5,4], "707a1": [1,-1,1,-4,4],
 "5077a1": [0,0,1,-7,6], "11197a1": [1,-1,1,-6,0], "11642a1": [1,-1,0,-16,28],
}
def lg(E,p,P):
    m=1
    while True:
        R=pari.ellmul(E,P,m)
        if R!=pari('[0]') and pari.valuation(R[0],p)<0: return pari.ellpadiclog(E,p,N,R)/m
        m+=1
def val(x):
    return int(pari.valuation(x, P_)) if x!=0 else 10**9
out=[]
for name,a in curves.items():
    E=pari.ellinit(a)
    try:
        rk=pari.ellrank(E); r=int(rk[0]); pts=list(rk[3])
    except Exception as e:
        print(name,"ellrank failed",e); continue
    if r<2 or len(pts)<r: print(name,"rank",r,"pts",len(pts),"skip"); continue
    pts=list(pari.ellsaturation(E,pts,100)) if hasattr(pari,'ellsaturation') else pts
    ss=[int(p) for p in pari.primes(40) if int(p)>=3 and pari.ellap(E,p)%p==0 and int(pari.ellglobalred(E)[0])%int(p)!=0][:2]
    for p in ss:
        P_=p
        ell=[lg(E,p,P) for P in pts]
        A=pari.matrix(r,r); B=pari.matrix(r,r)
        for i in range(r):
            for j in range(r):
                h=pari.ellpadicheight(E,p,N,pts[i],pts[j])
                A[i,j]=h[0]; B[i,j]=h[1]
        dev=min(val(B[i,j]+ell[i]*ell[j])-val(ell[i]*ell[j]) for i in range(r) for j in range(r))
        dA=pari.matdet(A); c1=pari.matdet(A+B)-dA
        R=pari.ellpadicregulator(E,p,N,pts)
        line=f"{name} r={r} p={p} a_p={pari.ellap(E,p)} | P1 relprec(B+ll^T)>={dev} | detA v={val(dA)} c1 v={val(c1)} | R=[v{val(R[0])},v{val(R[1])}]"
        # P2: compare R with (dA, c1) up to sign/order
        cands={'R0/dA':R[0]/dA if dA!=0 else None,'R1/c1':R[1]/c1 if c1!=0 else None,'R0/c1':R[0]/c1 if c1!=0 else None,'R1/dA':R[1]/dA if dA!=0 else None}
        line+=" | "+" ".join(f"{k}={pari.truncate(v) if v is not None else None}" for k,v in cands.items())
        print(line); sys.stdout.flush()
