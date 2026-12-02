# A-55: p-adic height mod p via Fermat quotient of numerator of x(mQ), vs PARI ellpadicregulator
import cypari2, json, sys, time
pari=cypari2.Pari(); pari.allocatemem(4*10**9)
A,B=map(int,sys.argv[1].split(':')); curves=json.load(open('rank2.json'))[A:B]
PMAX=int(sys.argv[2]); PMIN=5
def fq(X,p):  # Fermat quotient of integer X prime to p, mod p
    p2=p*p; return ((pow(X%p2,p-1,p2)-1)//p)%p
res=[]
def modp(x,p):
    if x==0 or int(pari.valuation(x,p))>0: return 0
    if int(pari.valuation(x,p))<0: print("NEGVAL",x,file=sys.stderr); return -1
    return int(pari.truncate(x))%p
for N,ai in curves:
    E=pari.ellinit(ai)
    pts=pari.ellrank(E)[3]
    pts=pari.ellsaturation(E,pts,200)
    P1,P2=pts[0],pts[1]; P3=pari.elladd(E,P1,P2)
    g=pari.ellglobalred(E); M=1
    # killing exponent of component groups: lcm of tamagawa numbers (sufficient)
    for c in g[3]: pass
    M=int(pari.lcm([int(x[3]) for x in pari.matrix_dummy]) ) if False else None
    tam=[int(pari.elllocalred(E,int(l))[3]) for l in pari.factor(N)[0]]
    M=1
    for c in tam: M=int(pari.lcm(M,c))
    for p in pari.primes([PMIN,PMAX]):
        p=int(p)
        if N%p==0: continue
        ap=int(pari.ellap(E,p))
        if ap%p==0 or (ap-1)%p==0: continue   # supersingular or anomalous
        # PARI side (minimal model)
        R=pari.ellpadicregulator(E,p,6,[P1,P2])
        hs=[pari.ellpadicregulator(E,p,6,[Q]) for Q in (P1,P2,P3)]
        vR=int(pari.valuation(R,p))
        Rn=modp(R/p**2,p) if vR>=2 else None
        hp=[modp(h/p,p) for h in hs]
        # Fermat quotient side
        mine=[]
        for Q in (P1,P2,P3):
            Qm=pari.ellmul(E,Q,M)
            # rank of apparition mod p
            Ep=pari.ellinit(ai,p)
            m=int(pari.ellorder(Ep,[pari.Mod(Qm[0],p),pari.Mod(Qm[1],p)])) if pari.denominator(Qm[0])%p!=0 else 1
            R2=pari.ellmul(E,Qm,m)
            X=int(pari.numerator(R2[0]))
            assert pari.denominator(R2[0])%p==0
            if (m*M)%p==0: mine.append(None); continue
            mine.append(fq(X,p)*pow(2*m*m*M*M,-1,p)%p)
        res.append(dict(N=N,p=p,vR=vR,Rn=Rn,hp=hp,mine=mine))
    print(N,'done',file=sys.stderr)
json.dump(res,open('fq_%d_%d_%d.json'%(A,B,PMAX),'w'))
