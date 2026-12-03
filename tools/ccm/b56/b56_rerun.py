# B-56: rerun of the two n=4 cases (the first run mistakenly used p=4, non-prime; those lines are discarded)
import sys; sys.path.insert(0,'.')
from b56_models import Ring, run
for A,(p,n,ns) in [(Ring('F[x,y]/m^2',2,[(2,0),(1,1),(0,2)],2),(2,4,600)),(Ring('F[x,y]/m^3',2,[(3,0),(2,1),(1,2),(0,3)],3),(2,4,300))]:
    print(f"{A.name} p={p} n={n} samples={ns}:", run(A,p,n,ns,seed=p*100+n,collisions=False)); sys.stdout.flush()
