# B-13 screening: rank-2 curves, squarefree N, Sha_an=1; for p in PS compute p-adic Gram (both PARI components and s2)
import sys, cypari2, signal
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM, _h)
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
lo=sys.argv[1]; PS=[int(x) for x in sys.argv[2].split(',')]; PREC=8
bsd={}
for l in open(f'/home/user/b13/data/allbsd.{lo}.r2'):
    t=l.split(); bsd[(t[0],t[1],t[2])]=t
out=open(f'/home/user/b13/out/scr.{lo}.tsv','w')
for l in open(f'/home/user/b13/data/allgens.{lo}.r2'):
    t=l.split()
    if t[4]!='2': continue
    b=bsd[(t[0],t[1],t[2])]; N=int(t[0])
    if not pari.issquarefree(N): continue
    tors=int(b[5]); cp=int(b[6]); sha=round(float(b[10]))
    if sha!=1: continue
    a=t[3]; E=pari.ellinit(pari(a))
    gens=t[6:8]
    P=[]
    for s in gens:
        X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; P.append(pari(f'[{X}/{Z},{Y}/{Z}]'))
    for p in PS:
        if N%p==0 or cp%p==0 or tors%p==0: continue
        ap=int(pari.ellap(E,p))
        if ap%p==0 or (ap-1)%p==0: continue
        if len(pari.ellisomat(E,p)[0])>1: continue
        try:
            signal.alarm(20)
            s2=pari.ellpadics2(E,p,PREC)
            H=[[pari.ellpadicheight(E,p,PREC,P[i],P[j]) for j in range(2)] for i in range(2)]
            signal.alarm(0)
        except BaseException as e:
            signal.alarm(0); print('skip',N,t[1],p,type(e).__name__,file=sys.stderr); continue
        c=[[H[i][j][0]-s2*H[i][j][1] for j in range(2)] for i in range(2)]
        o=[[H[i][j][0] for j in range(2)] for i in range(2)]
        def enc(m): return ';'.join(str(m[i][j]) for (i,j) in [(0,0),(0,1),(1,1)])
        def vals(m):
            v=[int(pari.valuation(m[i][j],p)) if m[i][j]!=0 else 99 for (i,j) in [(0,0),(0,1),(1,1)]]
            d=m[0][0]*m[1][1]-m[0][1]**2; dv=int(pari.valuation(d,p)) if d!=0 else 99
            return min(v), dv
        e1c,dc=vals(c); e1o,do=vals(o)
        out.write(f"{N}\t{t[1]}{t[2]}\t{a}\t{p}\t{ap}\t{cp}\t{tors}\t{s2}\t{e1c}\t{dc}\t{e1o}\t{do}\t{gens[0]}\t{gens[1]}\t{enc(c)}\t{enc(o)}\n"); out.flush()
print('done',lo)
