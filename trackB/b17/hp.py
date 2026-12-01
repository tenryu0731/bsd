# B-17: unit-part Legendre symbol of canonical p-adic height det, per curve, per p
import sys, cypari2, signal
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM, _h)
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
R=int(sys.argv[1]); NCUR=int(sys.argv[2]); PREC=int(sys.argv[3]) if len(sys.argv)>3 else 10
D='/home/user/b17/data/'
bsd={}
for l in open(D+'allbsd.00000-09999'):
    t=l.split(); bsd[(t[0],t[1],t[2])]=t
PS=[int(p) for p in pari.primes([5,300])]
out=open(f'/home/user/b17/out/r{R}.tsv','a')
done=set(l.split('\t')[0]+l.split('\t')[1] for l in open(f'/home/user/b17/out/r{R}.tsv'))
ncur=0
for l in open(D+'allgens.00000-09999'):
    t=l.split()
    if t[2]!='1' or t[4]!=str(R): continue
    b=bsd[(t[0],t[1],t[2])]; N=int(t[0])
    if not pari.issquarefree(N): continue
    tors=int(b[5]); cp=int(b[6]); sha=round(float(b[10]))
    if sha!=1: continue
    ncur+=1
    if ncur>NCUR: break
    if (t[0]+t[1]) in done: continue
    E=pari.ellinit(pari(t[3]))
    P=[]
    for s in t[6:6+R]:
        X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; P.append(pari(f'[{X}/{Z},{Y}/{Z}]'))
    for p in PS:
        if N%p==0 or cp%p==0 or tors%p==0: continue
        ap=int(pari.ellap(E,p))
        if ap%p==0 or (ap-1)%p==0: continue
        if len(pari.ellisomat(E,p)[0])>1: continue
        try:
            signal.alarm(60)
            s2=pari.ellpadics2(E,p,PREC)
            H=[[None]*R for _ in range(R)]
            for i in range(R):
                for j in range(i,R):
                    h=pari.ellpadicheight(E,p,PREC,P[i],P[j]); H[i][j]=H[j][i]=h[0]-s2*h[1]
            signal.alarm(0)
        except BaseException as e:
            signal.alarm(0); print('skip',N,t[1],p,type(e).__name__,file=sys.stderr,flush=True); continue
        d=pari.matdet(pari.matrix(R,R,[H[i][j] for i in range(R) for j in range(R)]))
        if d==0: print('zero',N,p,file=sys.stderr); continue
        v=int(pari.valuation(d,p)); pr=int(pari.padicprec(d,p))
        if pr<=v: print('lowprec',N,t[1],p,v,pr,file=sys.stderr,flush=True); continue
        u=int(pari.truncate(d*pari(p)**(-v)))%p
        eps=int(pari.kronecker(u,p))
        out.write(f"{N}\t{t[1]}\t{p}\t{ap}\t{v}\t{pr}\t{u}\t{eps}\t{t[3]}\n"); out.flush()
