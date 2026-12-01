"""A-40: identify PARI's ellpadicregulator convention against the pencil (det A, c1).
Hypothesis (recorded before running): PARI returns Reg_p in the basis (omega, phi(omega))
(Stein-Wuthrich §4.4 recommendation), i.e. dA*omega + c1*eta = R0*omega + R1*phi(omega),
possibly times one common scalar s.  Test: s0 = (R0 + u R1)/dA and s1 = v R1 / c1 agree,
where phi(omega) = u omega + v eta from ellpadicfrobenius."""
import cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**9); N=10
tests=[("389a1",[0,1,1,-2,0],107),("446d1",[1,-1,0,-4,4],19),("655a1",[1,-1,1,-1,2],11),("5077a1",[0,0,1,-7,6],37),("11642a1",[1,-1,0,-16,28],59),("5077a1",[0,0,1,-7,6],3)]
for name,a,p in tests:
    E=pari.ellinit(a); rk=pari.ellrank(E); r=int(rk[0]); pts=list(rk[3])
    A=pari.matrix(r,r); B=pari.matrix(r,r)
    for i in range(r):
        for j in range(r):
            h=pari.ellpadicheight(E,p,N,pts[i],pts[j]); A[i,j]=h[0]; B[i,j]=h[1]
    dA=pari.matdet(A); c1=pari.matdet(A+B)-dA
    R=pari.ellpadicregulator(E,p,N,pts)
    F=pari.ellpadicfrobenius(E,p,N); u=F[0,0]; v=F[1,0]
    s0=(R[0]+u*R[1])/dA; s1=v*R[1]/c1
    d=s0-s1
    print(name,p,"s0=",pari.truncate(s0),"s1=",pari.truncate(s1),"v(s0-s1)-v(s0)=",(pari.valuation(d,p)-pari.valuation(s0,p)) if d!=0 else "exact")
