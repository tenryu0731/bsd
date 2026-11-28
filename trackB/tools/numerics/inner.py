import mpmath as mp, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from e1s import E1
from lnum import legendre
mp.mp.dps=20
n=int(sys.argv[1])
# v: (2+2i)-torsion primitive: v = a/(2+2i), a in {1,i,-1,-i} weights eps(f v) ; f v = n a -> eps(n a)
def eps(c):
    for u in [1,1j,-1,-1j]:
        d=(c-u)/(2+2j)
        if abs(d.real-round(d.real))<1e-9 and abs(d.imag-round(d.imag))<1e-9: return u
vs=[(a/(2+2j), eps(n*a)) for a in [1,1j,-1,-1j]]
def I(u,s):
    return sum(w*E1(mp.mpc(u)+mp.mpc(v),s) for v,w in vs)
h=mp.mpf('1e-6')
res=[]
for a in range(1,4):
    for b in range(0,3):
        u=complex(a,b)/n
        ch=legendre(8*(a*a+b*b),n)
        i0=I(u,1); ip=I(u,1+h); im=I(u,1-h)
        i1=(ip-im)/(2*h); i2=(ip-2*i0+im)/h**2
        print(a,b,ch, mp.nstr(i0,8), mp.nstr(i1,8), mp.nstr(i1/i0,8))
