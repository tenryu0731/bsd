# B-77: rank of E_u(Q) vs the tropical non-vanishing condition of Shnidman-Sweeting 2612.00332 Cor 5.7
# E_u: (u+3)y^2 = x(x-1)(x-u)  ->  Y^2 = X(X-(u+3))(X-u(u+3)),  t = 1-u
# trop condition (Prop 5.5 / Cor 5.7, 2-adic image condition not checked): numerator of t has an odd prime factor
import cypari2, sys
from fractions import Fraction
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
def cond(t):
    n = abs(t.numerator)
    while n % 2 == 0: n //= 2
    return n > 1
us=set()
for a in range(-30,31):
    for b in range(1,6):
        u=Fraction(a,b)
        if u in (0,1,-3): continue
        if max(abs(u.numerator),u.denominator)<=30: us.add(u)
us=sorted(us,key=lambda u:(max(abs(u.numerator),u.denominator),u))
rows=[]
for u in us[:int(sys.argv[1]) if len(sys.argv)>1 else 80]:
    A=u+3; B=u*(u+3)
    # Y^2 = X^3 - (A+B) X^2 + A B X
    a2=-(A+B); a4=A*B
    E=pari.ellinit([0,str(a2),0,str(a4),0])
    E=pari.ellminimalmodel(E)
    N=pari.ellglobalred(E)[0]
    try:
        r=pari.ellrank(E)
        lo,hi=int(r[0]),int(r[1])
    except Exception as e:
        lo,hi=-1,-1
    ar=None
    if lo!=hi and int(N)<10**7:
        ar=int(pari.ellanalyticrank(E)[0])
    t=1-u
    rows.append((str(u),cond(t),lo,hi,ar,int(N)))
    print(rows[-1],flush=True)
