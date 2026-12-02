# check X(mQ) == ± d((m+1)Q) d((m-1)Q) / D^2  (mod p^2), Q in good subgroup, m = rank of apparition
import cypari2, json, math
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
cur=json.load(open('rank2.json'))[:6]; ok=0; bad=0
for N,ai in cur:
    E=pari.ellinit(ai); pts=pari.ellsaturation(E,pari.ellrank(E)[3],200)
    M=1
    for l in pari.factor(N)[0]: M=int(pari.lcm(M,int(pari.elllocalred(E,int(l))[3])))
    for P in pts:
        Q=pari.ellmul(E,P,M); D=math.isqrt(int(pari.denominator(Q[0])))
        for p in pari.primes([5,200]):
            p=int(p)
            if N%p==0 or D%p==0: continue
            Ep=pari.ellinit(ai,p); m=int(pari.ellorder(Ep,[pari.Mod(Q[0],p),pari.Mod(Q[1],p)]))
            X=int(pari.numerator(pari.ellmul(E,Q,m)[0]))
            dd=lambda k: math.isqrt(int(pari.denominator(pari.ellmul(E,Q,k)[0])))
            rhs=dd(m+1)*dd(m-1)*pow(D,-2,p*p)
            if (X-rhs)%(p*p)==0 or (X+rhs)%(p*p)==0: ok+=1
            else: bad+=1
print('EDS form ok',ok,'bad',bad)
