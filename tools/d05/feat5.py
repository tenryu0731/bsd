# D-05 extra covariates for the shape regression (no L*): log|Delta|, log Omega, log(|j|+1), sgnDelta, nbad, nadd, naive height of a-invariants,
# number of LLL-basis points not on E0 at bad primes (reduction image, cf. d03/feat.py), min canonical height of the 3 saturated gens.
# usage: python3 feat5.py all_t.tsv out.tsv
import sys, os, math, cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**8, silent=True); pari.set_real_precision(38)
IN,OUT=sys.argv[1:3]
done=set(l.split('\t')[0] for l in open(OUT)) if os.path.exists(OUT) else set()
fo=open(OUT,'a')
for l in open(IN):
    f=l.rstrip('\n').split('\t')
    if len(f)<14 or f[0] in done: continue
    a=[int(x) for x in f[11].split(',')]; E=pari.ellinit(a); N=int(f[1])
    D=int(E.disc()); fac=pari.factor(N); bad=[int(p) for p in fac[0]]; ex=[int(e) for e in fac[1]]
    P=[pari('['+g+']') for g in f[10].split(';')]
    noff=0
    for p in bad:
        for Q in P:
            if int(pari.denominator(Q[0]))%p==0: continue
            if int(pari.elllocalred(E,p)[0])==0: continue
            # point reduces to singular point?  use ellreduction-free test via tamagawa: component group via ellpointtoz not available; use ellglobalred-free check
            x=pari.Mod(Q[0],p); y=pari.Mod(Q[1],p)
            a1,a2,a3,a4,a6=a
            if (a1*y-3*x*x-2*a2*x-a4)==0 and (2*y+a1*x+a3)==0: noff+=1
    hmin=min(float(pari.ellheight(E,Q)) for Q in P)
    cols=[f[0],math.log(abs(D)),math.log(float(f[6])),math.log(abs(float(E.j()))+1),1 if D>0 else -1,len(bad),sum(1 for e in ex if e>=2),
          max(math.log(abs(x)+1)/w for x,w in zip(a,[1,2,3,4,6])),noff,hmin]
    fo.write('\t'.join(map(str,cols))+'\n'); fo.flush()
print('ok')
