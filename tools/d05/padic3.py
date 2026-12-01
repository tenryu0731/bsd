# D-05: canonical p-adic height Gram (3x3) mod p on the real-LLL basis, p in PRIMES (env, default 3,5,7,11,13); + real shape (successive minima).
# p used iff p∤N, a_p not 0,1 mod p (good ordinary non-anomalous), p∤∏c. canonical G = M1 - s2*M2 (ellpadicheightmatrix, ellpadics2).
# out columns: key N sha s T cprod Reg s1 od | per p: p:k:detv-3k:rank:kernelline(or -) ; 'X' if p not usable, 'TO' timeout
# usage: python3 padic3.py in.tsv out.tsv
import cypari2, sys, signal, os, itertools, math
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.default("nbthreads",1); pari.set_real_precision(38)
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM,_h)
IN,OUT=sys.argv[1:3]
PRIMES=[int(x) for x in os.environ.get("PRIMES","3,5,7,11,13").split(",")]
done=set(l.split('\t')[0] for l in open(OUT)) if os.path.exists(OUT) else set()
fo=open(OUT,'a')
PREC={3:10,5:8,7:7,11:6,13:6}
def det3i(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def rank_mod(M,p):
    return int(pari.matrank(pari.Mod(1,p)*M))
def kernel_line(M,p):
    K=pari.matker(pari.Mod(1,p)*M)
    v=[int(pari.lift(K[i,0])) for i in range(3)]
    for i in range(3):
        if v[i]%p: inv=pow(v[i],-1,p); return ''.join(str(x*inv%p) for x in v)
for line in open(IN):
    f=line.rstrip('\n').split('\t')
    if len(f)<14 or f[0] in done: continue
    key=f[0]; N=int(f[1]); c=int(f[5])
    a=[int(x) for x in f[11].split(',')]; E=pari.ellinit(a)
    P=[pari('['+g+']') for g in f[10].split(';')]
    Gr=pari.ellheightmatrix(E,P); U=pari.qflllgram(Gr)
    B=[]
    for j in range(3):
        Q=[0]
        for i in range(3):
            Q=pari.elladd(E,Q,pari.ellmul(E,P[i],U[i,j]))
        B.append(Q)
    G=pari.ellheightmatrix(E,B); Reg=float(pari.matdet(G))
    Gf=[[float(G[i,j]) for j in range(3)] for i in range(3)]
    vs=[]
    for cvec in itertools.product(range(-3,4),repeat=3):
        if not any(cvec): continue
        n=sum(cvec[i]*cvec[j]*Gf[i][j] for i in range(3) for j in range(3)); vs.append((n,cvec))
    vs.sort(); mins=[]; basis=[]
    for n,cv in vs:
        if len(basis)==0 or (len(basis)==1 and any(cv[i]*basis[0][j]!=cv[j]*basis[0][i] for i in range(3) for j in range(3))) or \
           (len(basis)==2 and det3i(basis[0],basis[1],cv)!=0):
            basis.append(cv); mins.append(n)
        if len(basis)==3: break
    s1=mins[0]/Reg**(1/3); od=mins[0]*mins[1]*mins[2]/Reg
    cols=[key,N,f[9],f[3],f[4],c,Reg,s1,od]
    for p in PRIMES:
        ap=int(pari.ellap(E,p))
        if N%p==0 or ap%p in (0,1) or c%p==0: cols.append(f'{p}:X'); continue
        try:
            signal.alarm(180)
            M=pari.ellpadicheightmatrix(E,p,PREC[p],B); s2=pari.ellpadics2(E,p,PREC[p])
            H=M[0]-s2*M[1]
            signal.alarm(0)
        except BaseException:
            signal.alarm(0); cols.append(f'{p}:TO'); continue
        vals=[int(pari.valuation(H[i,j],p)) if H[i,j]!=0 else 99 for i in range(3) for j in range(3)]
        k=min(vals); Hb=H*pari(p)**(-k)
        Mi=pari.matrix(3,3,[int(pari.lift(pari.Mod(pari.truncate(Hb[i,j]),p))) for i in range(3) for j in range(3)])
        dt=pari.matdet(H); dv=int(pari.valuation(dt,p)) if dt!=0 else 99
        r=rank_mod(Mi,p); kl=kernel_line(Mi,p) if r==2 else '-'
        cols.append(f'{p}:{k}:{dv-3*k}:{r}:{kl}')
    fo.write('\t'.join(map(str,cols))+'\n'); fo.flush()
print('ok')
