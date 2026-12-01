# B-16 screening: rank-3 curves, squarefree N, Sha_an=1; canonical p-adic Gram H~ = (H[1]-s2*H[2])/log_p(1+p)
import sys, cypari2, signal
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM, _h)
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
PS=[int(x) for x in sys.argv[1].split(',')]; PREC=10
bsd={}
for l in open('data/allbsd.r3'):
    t=l.split(); bsd[(t[0],t[1],t[2])]=t
for l in open('data/allgens.r3'):
    t=l.split(); N=int(t[0])
    if not pari.issquarefree(N): continue
    b=bsd[(t[0],t[1],t[2])]
    tors=int(b[5]); cp=int(b[6]); sha=round(float(b[10]))
    if sha!=1: print('sha',t[0],t[1],t[2],sha,file=sys.stderr); continue
    a=t[3]; E=pari.ellinit(pari(a)); gens=t[6:9]
    P=[]
    for s in gens:
        X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; P.append(pari(f'[{X}/{Z},{Y}/{Z}]'))
    for p in PS:
        why=None
        if N%p==0: why='bad'
        elif cp%p==0: why='cp'
        elif tors%p==0: why='tors'
        else:
            ap=int(pari.ellap(E,p))
            if ap%p==0: why='ss'
            elif (ap-1)%p==0: why='anom'
            elif len(pari.ellisomat(E,p)[0])>1: why='isog'
        if why: print('skip',N,t[1]+t[2],p,why,file=sys.stderr); continue
        try:
            signal.alarm(60)
            s2=pari.ellpadics2(E,p,PREC); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
            H=[[None]*3 for _ in range(3)]
            for i in range(3):
                for j in range(i,3):
                    h=pari.ellpadicheight(E,p,PREC,P[i],P[j]); H[i][j]=H[j][i]=(h[0]-s2*h[1])/lg
            signal.alarm(0)
        except BaseException as e:
            signal.alarm(0); print('timeout',N,t[1]+t[2],p,type(e).__name__,file=sys.stderr); continue
        Hm=pari.matrix(3,3,[H[i][j] for i in range(3) for j in range(3)])
        d=pari.matdet(Hm)
        v=lambda x: int(pari.valuation(x,p)) if x!=0 else 99
        e1=min(v(H[i][j]) for i in range(3) for j in range(3))
        print(f"{N}\t{t[1]}{t[2]}\t{a}\t{p}\t{ap}\t{cp}\t{tors}\t{e1}\t{v(d)}\t{' '.join(gens)}\t{';'.join(str(H[i][j]) for i in range(3) for j in range(i,3))}",flush=True)
