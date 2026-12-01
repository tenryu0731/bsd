import cypari2, sys
pari=cypari2.Pari()
N=int(sys.argv[1]); ell=int(sys.argv[2]); lim=int(sys.argv[3])
qs=[int(q) for q in pari.factor(N)[0]]
out=[]
for D in range(-3,-lim,-1):
    if not pari.isfundamental(D): continue
    if pari.kronecker(D,ell)!=-1: continue
    if any(pari.kronecker(D,q)!=1 for q in qs): continue
    out.append((D,int(pari.qfbclassno(D))))
print(out[:60])
