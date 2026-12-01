import cypari2, random
from eds import *
pari=cypari2.Pari()
ai=[0,-1,1,-2,0]  # 709a1
E=pari(f'ellinit({ai})')
P=pari('[-1,0]')
x=pari.denominator(P[0]); d=int(pari.sqrtint(x)); A=int(P[0]*x); B=int(P[1]*d**3)
W=W_upto(ai,A,B,d,30)
ok=True
for n in range(1,31):
    Q=pari.ellmul(E,P,n)
    dn=int(pari.sqrtint(pari.denominator(Q[0])))
    if dn!=d*abs(W[n]): ok=False; print("mismatch",n,dn,W[n])
print("exact ok",ok)
for l in [1009, 7919, 104729]:
    for n in [5,6,7,13,17,24,29]:
        assert Wn_mod(ai,A,B,d,l,n)==W[n]%l,(l,n)
print("mod ok")
