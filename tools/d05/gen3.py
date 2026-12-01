# D-05 family G: y^2 = x^3 + a2 x^2 + a4 x + a6 through 3 random integral points (Vandermonde solve, scale to integral),
# minimal model, root number -1, N in [Nlo,Nhi] -> rank >= 3 forced. ellrank with the 3 points as hint; r=R=3 -> saturate -> Reg -> L'''(1)/6 -> Sha_an.
# s=0 curves get the full L''' only with probability QS (env, default 1): controls are a uniform subsample, s>0 all kept.
# usage: python3 gen3.py seed X Y Nlo Nhi tag   (appends out/t.<tag><seed>.tsv, out/c.<tag><seed>.tsv; same columns as search3.py)
import cypari2, sys, os, glob, signal, random
from fractions import Fraction as Fr
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM,_h)
pari=cypari2.Pari(); pari.allocatemem(4*10**8, silent=True); pari.set_real_precision(38); pari.default("nbthreads",1)
QS=float(os.environ.get('QS','1'));seed=int(sys.argv[1]); X=int(sys.argv[2]); Y=int(sys.argv[3]); Nlo=float(sys.argv[4]); Nhi=float(sys.argv[5]); tag=sys.argv[6]
os.makedirs('out',exist_ok=True)
seen=set()
for fn in glob.glob('out/t.*.tsv')+glob.glob('out/c.G*.tsv'):
    for l in open(fn):
        f=l.rstrip('\n').split('\t')
        if fn.split('/')[-1].startswith('t.') and len(f)>11: seen.add(f[11])
        elif len(f)>5: seen.add(f[5])
OUT=f'out/t.{tag}{seed}.tsv'; CF=f'out/c.{tag}{seed}.tsv'
fo=open(OUT,'a'); fc=open(CF,'a')
cnt=sum(1 for _ in open(CF))+sum(1 for _ in open(OUT))
rng=random.Random(seed*1000003+cnt)
start=cnt
while cnt-start<int(os.environ.get('MAXC','30000')):
    xs=rng.sample(range(-X,X+1),3); ys=[rng.choice([i for i in range(-Y,Y+1) if i]) for _ in range(3)]
    # solve a2 x^2 + a4 x + a6 = y^2 - x^3 (exact, Cramer)
    import itertools
    r=[Fr(yi*yi-xi**3) for xi,yi in zip(xs,ys)]
    def det3(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
    Mv=[[Fr(xi*xi),Fr(xi),Fr(1)] for xi in xs]; D=det3(Mv)
    sol=[]
    for j in range(3):
        Mj=[row[:] for row in Mv]
        for i in range(3): Mj[i][j]=r[i]
        sol.append(det3(Mj)/D)
    a2,a4,a6=sol
    u=1
    for p_,e in [(int(q),int(k)) for q,k in zip(*pari.factor(int(pari.lcm([a2.denominator,a4.denominator,a6.denominator]))))] if max(a2.denominator,a4.denominator,a6.denominator)>1 else []:
        u*=p_**((e+1)//2)
    A=[0,int(a2*u**2),0,int(a4*u**4),int(a6*u**6)]
    if Fr(A[1])!=a2*u**2 or Fr(A[3])!=a4*u**4 or Fr(A[4])!=a6*u**6: continue
    try:
        E0=pari.ellinit(A)
        if E0.disc()==0: continue
    except Exception: continue
    mm=pari(f'my(v,E=ellminimalmodel(ellinit({A}),&v));[E[1..5],v]'); E=pari.ellinit(mm[0]); ch=mm[1]
    ainv=','.join(str(x) for x in E[:5])
    if ainv in seen: continue
    seen.add(ainv)
    gr=pari.ellglobalred(E); N=int(gr[0])
    key=f'{tag}{seed}:{os.getpid()}:{cnt}'; cnt+=1
    if not (Nlo<=N<=Nhi) or int(pari.ellrootno(E))!=-1:
        continue
    pts=[pari.ellchangepoint(pari([u*u*xi,u**3*yi]),ch) for xi,yi in zip(xs,ys)]
    try:
        signal.alarm(120); rk=pari.ellrank(E,0,pts); signal.alarm(0)
    except BaseException:
        signal.alarm(0); fc.write(f'{key}\t{N}\tTO\t\t\t{ainv}\n'); fc.flush(); continue
    if not (int(rk[0])==3 and int(rk[1])==3) or (int(rk[2])==0 and rng.random()>QS):
        fc.write(f'{key}\t{N}\t{int(rk[0])}\t{int(rk[1])}\t{int(rk[2])}\t{ainv}\n'); fc.flush(); continue
    try:
        signal.alarm(900)
        S=pari.ellsaturation(E,rk[3],100)
        R=pari.matdet(pari.ellheightmatrix(E,S))
        ar=pari.ellanalyticrank(E)
        signal.alarm(0)
        T=int(pari.elltors(E)[0]); c=int(gr[2])
        om=E.omega()[0]*(2 if E.disc()>0 else 1)
        Lst=ar[1]/6 if int(ar[0])==3 else pari(0)
        sha=Lst*T*T/(om*R*c)
        gens=';'.join(f'{P[0]},{P[1]}' for P in S)
        fo.write('\t'.join(map(str,[key,N,int(ar[0]),int(rk[2]),T,c,float(om),float(Lst),float(R),float(sha),gens,ainv,0,0]))+'\n'); fo.flush()
    except BaseException as e:
        signal.alarm(0); fo.write(f'{key}\t{N}\tERR\t{e!r}\n'); fo.flush()
