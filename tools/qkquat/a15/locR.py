import sys
from red import ffstuff, pari
ainv=eval(sys.argv[1]); p=int(sys.argv[2]); k=int(sys.argv[3]); ell=int(sys.argv[4]); gens=pari(sys.argv[5])
E=pari.ellinit(ainv)
lam=[]
for P in gens:
    lg=pari.ellpadiclog(E,p,10,pari.ellmul(E,P,2*(p+1)))
    lam.append(int(pari.lift(pari.Mod(pari.truncate(lg/p),p**k))))
l1,l2=lam
a,Ef,dlog=ffstuff(ainv,ell,p,k)
d=[dlog([pari.Mod(P[0],ell)*a**0,pari.Mod(P[1],ell)*a**0]) for P in gens]
R=(l2*d[0]-l1*d[1])%p**k
print("l1,l2",l1,l2,"dlog P1,P2",d,"dlog R",R)
