import mpmath as mp, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from lnum import Lval, legendre
mp.mp.dps=30
q=mp.exp(-mp.pi)
def wp(z):
    v=mp.pi*z
    t0=mp.jtheta(1,v,q); t1=mp.jtheta(1,v,q,1); t2=mp.jtheta(1,v,q,2)
    return -mp.pi - mp.pi**2*(t2*t0-t1**2)/t0**2
c=wp(mp.mpf(1)/2)
Om1=mp.mpf('2.6220575542921198104648395898911194136827549514316')
def D(n,triv=False):
    s=mp.mpc(0)
    for a in range(n):
        for b in range(n):
            if a==0 and b==0: continue
            ch=1 if triv else legendre(8*(a*a+b*b),n)
            if ch==0: continue
            X=wp(mp.mpc(a,b)/n)/c
            s+=ch/(X**2+1)
    return s
if __name__=="__main__":
    print("c",c)
    for n in [3,11,19,43,17,41,7,5,13]:
        L=Lval(n); Om=Om1/mp.sqrt(n)
        d=D(n); dt=D(n,True)
        print(n, mp.nstr(L/Om,10), mp.nstr(d,12), mp.nstr(dt,10), mp.nstr((L/Om)/d.real if abs(d)>1e-9 else 0,10))
