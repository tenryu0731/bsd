"""B-23: Epstein zeta Z(s;k)=sum' (m^2+k n^2)^{-s} (Chowla-Selberg). Center s=1/2, sign +1.
Accidental central zero in the continuous family k>0 (operator-free in the sense: not a characteristic determinant)."""
import mpmath as mp
mp.mp.dps = 40
def Z(s, k, J=40):
    t = 2*mp.zeta(2*s) + 2*mp.sqrt(mp.pi)*mp.gamma(s-0.5)/mp.gamma(s)*k**(0.5-s)*mp.zeta(2*s-1)
    bes = 0
    for n in range(1, J):
        for j in range(1, J):
            x = 2*mp.pi*j*n*mp.sqrt(k)
            if x > 200: break
            bes += (mp.mpf(j)/n)**(s-0.5)*mp.besselk(s-0.5, x)
    return t + 8*mp.pi**s/mp.gamma(s)*k**((0.5-s)/2)*bes
def Zc(k):  # value at center via symmetric limit
    h = mp.mpf(10)**-15
    return (Z(0.5+h, k) + Z(0.5-h, k))/2
for k in [1, 2, 3, 5, 7, 8, 10]:
    print(k, mp.nstr(Zc(k), 12))
ks = mp.findroot(Zc, 7.0)
print("k* =", mp.nstr(ks, 20))
d = mp.diff(lambda s: Z(s, ks), 0.5 + mp.mpf(10)**-12)
print("Z'(1/2; k*) =", mp.nstr(d, 12))
