import cypari2, sys
sys.path.insert(0,'/mnt/project-files/bsd-research/trackA-tools/a165')
from curves import CURVES
pari=cypari2.Pari(); pari.allocatemem(8*10**9)
n=10; seen=set()
for ai,p,d,c2 in CURVES+[([0,0,1,-13,18],5,-8,None),([0,0,1,2,9],5,-8,None)]:
  if (tuple(ai),p) in seen: continue
  seen.add((tuple(ai),p))
  try:
    E=pari.ellinit(ai); gr=pari.ellglobalred(E); N=int(gr[0])
    pts=pari.ellsaturation(E,pari.ellrank(E)[3],100)
    A=pari(gr[2])/pari(pari.elltors(E)[0])**2
    qp=pari.ellpadicbsd(E,p,n)[1]/pari.ellpadicregulator(E,p,n,pts)*A
    r=qp/A-1
    print(N,p,'A',A,'v_p(qp/A-1) >=',pari.valuation(r,p) if r!=0 else 'exact', 'prec',pari.padicprec(qp,p),flush=True)
  except Exception as e: print(ai,p,'ERR',str(e)[:80],flush=True)
