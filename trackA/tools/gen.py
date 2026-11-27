import math, sys
from fractions import Fraction as F
exec(open('num.py').read().split('for n in')[0])
def consts(n,even):
    if even: lo=F(2*3141592,10**6)/(8*n); hi=F(2*3141593,10**6)/(8*n)
    else: lo=F(2*3141592,10**6)/(n*F(5656855,10**6)); hi=F(2*3141593,10**6)/(n*F(5656854,10**6))
    bl=F(math.floor(lo*10**7),10**7); bh=F(math.ceil(hi*10**7),10**7)
    P=lambda c:1-c+c**2/2-c**3/6-F(5,96)*c**4
    Q=lambda c:1-c+c**2/2-c**3/6+F(5,96)*c**4
    rl=F(math.floor(P(bh)*10**7),10**7); rh=F(math.ceil(Q(bl)*10**7),10**7)
    return bl,bh,rl,rh
def cert(n,even,R,g,M):
    bl,bh,rl,rh=consts(n,even)
    S=F(0)
    for x1 in range(-R,R+1):
      for x2 in range(-R,R+1):
        a=aco(x1,x2)
        N=x1*x1+x2*x2
        if a!=0:
          a=a*jac(N,n)*(ch8.get(N%8,0) if even else 1)
        if a==0: continue
        if a>0: S+=a*rl**N/(bh*N)
        else: S+=a*rh**N/(bl*N)
    K=(R+1)**2
    assert (bl-g)*K>=M
    Tq=F(10,27)**M*((1+2*g)**2/(2*g*g))*(1+(1+2*g)/g)/(bl*K)
    return float(S-Tq), (bl,bh,rl,rh)
for args in [(19,0,14,F(1,70),9),(5,1,8,F(1,27),9),(13,1,14,F(1,70),9),(11,0,10,F(1,40),9)]:
    print(args[:2], cert(*args))
