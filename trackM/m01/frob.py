import cypari2
P = cypari2.Pari(); P.allocatemem(2*10**9)
E=P.ellinit([0,1,1,-2,0])
for p in [5,7,11]:
    n=40
    F=P.ellpadicfrobenius(E,p,n)   # matrix on (omega, eta) basis
    s2=P.ellpadics2(E,p,n)
    # unit eigenvalue: root of x^2 - a_p x + p that is a unit
    print('p',p,'F=',F)
    print('  s2=',s2)
    # eigenvector of F for unit root: (F - beta I) kills? unit root alpha; eigenvector v with F v = alpha v
    r = P('(F,p,ap)->my(al=polrootspadic(x^2-ap*x+p,p,%d)); al=if(valuation(al[1],p)==0,al[1],al[2]); my(M=F-al*matid(2)); [al, M]'%n)(F,p,P.ellap(E,p))
    al, M = r[0], r[1]
    # kernel vector (a,b) of M: a*M[1,1]+b*M[1,2]=0 -> ratio a/b = -M[1,2]/M[1,1]
    print('  ratio from row1 (coef of omega per eta):', -M[0][1]/M[0][0] if False else P('(M)->-M[1,2]/M[1,1]')(M))
    print('  ratio from row2:', P('(M)->-M[2,2]/M[2,1]')(M))
