import mpmath as mp, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from lnum import E1s, legendre, eps
mp.mp.dps=25
def E1(z,s,R=6):
    z=mp.mpc(z); tot1=mp.mpc(0); tot2=mp.mpc(0)
    for a in range(-R,R+1):
        for b in range(-R,R+1):
            w=z+mp.mpc(a,b); r2=abs(w)**2
            if r2>0: tot1+=mp.conj(w)*r2**(-s)*mp.gammainc(s,mp.pi*r2)
            if a==0 and b==0: continue
            xi=mp.mpc(a,b); x2=a*a+b*b
            ph=mp.exp(2j*mp.pi*(a*z.real+b*z.imag))
            tot2+=(-1j)*mp.conj(xi)*mp.mpf(x2)**(s-2)*mp.gammainc(2-s,mp.pi*x2)*ph
    return (tot1+mp.pi**(2*s-2)*tot2)/mp.gamma(s)
if __name__=="__main__":
    for z in [mp.mpc(0.3,0.1), mp.mpc(1,2)/7]:
        print(E1(z,1), E1s(z))
