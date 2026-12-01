# D-03 features for rank-2 curves from out/s.*.tsv (cf. trackH/h18/feat*.py). usage: python3 feat.py <infile> <outfile>
import sys, math, cypari2, os, signal
from fractions import Fraction as Fr
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM, _h)
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.set_real_precision(38)
IN,OUT=sys.argv[1],sys.argv[2]
done=set()
if os.path.exists(OUT):
    for l in open(OUT): done.add(l.split('\t')[0])
primes=[int(p) for p in pari('primes(1229)')]; small=[p for p in primes if p<50]
def redtau(t):
    for _ in range(1000):
        t=complex(t.real-round(t.real),t.imag)
        if abs(t)<1-1e-12: t=-1/t
        else: break
    return abs(t.real),t.imag
def onE0(a,x,y,p):
    a1,a2,a3,a4,a6=a
    if x.denominator%p==0: return 1
    X,Y=x.numerator*pow(x.denominator,-1,p)%p, y.numerator*pow(y.denominator,-1,p)%p
    return 0 if ((a1*Y-3*X*X-2*a2*X-a4)%p==0 and (2*Y+a1*X+a3)%p==0) else 1
def add(P,Q,a,p):
    a1,a2,a3,a4,a6=a
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2+a1*x2+a3)%p==0: return None
    if x1==x2: lam=(3*x1*x1+2*a2*x1+a4-a1*y1)*pow(2*y1+a1*x1+a3,-1,p)%p
    else: lam=(y2-y1)*pow(x2-x1,-1,p)%p
    nu=(y1-lam*x1)%p; x3=(lam*lam+a1*lam-a2-x1-x2)%p; y3=(-(lam+a1)*x3-nu-a3)%p
    return (x3,y3)
hdr=None
fo=open(OUT,'a')
for l in open(IN):
    t=l.rstrip('\n').split('\t')
    if len(t)<11 or t[2]=='ERR' or t[0] in done: continue
    key=t[0]; N=int(t[1]); ar=int(t[2]); s=int(t[3]); T=int(t[4]); c=int(t[5]); Om=float(t[6]); Lst=float(t[7]); Reg=float(t[8]); sha=float(t[9])
    if ar!=2: continue
    a=[int(v) for v in key.strip('[]').split(',')]
    E=pari.ellinit(a)
    P=[[pari(u) for u in g.split(',')] for g in t[10].split(';')]
    if len(P)<2: continue
    G=pari.ellheightmatrix(E,P); U=pari.qflllgram(G); Gr=U.mattranspose()*G*U
    A,B,C=float(Gr[0][0]),float(Gr[0][1]),float(Gr[1][1])
    sx,sy=redtau(complex(B/A,math.sqrt(max(A*C-B*B,0))/A))
    Bv=[pari.elladd(E,pari.ellmul(E,P[0],int(U[0][j])),pari.ellmul(E,P[1],int(U[1][j]))) for j in range(2)]
    Bq=[(Fr(int(pari.numerator(Q[0])),int(pari.denominator(Q[0]))),Fr(int(pari.numerator(Q[1])),int(pari.denominator(Q[1])))) for Q in Bv]
    f={'key':key,'N':N,'s':s,'T':T,'cprod':c,'Om':Om,'Lst':Lst,'Reg':Reg,'Sha':sha,'lam1':min(A,C),'sx':sx,'sy':sy}
    disc=int(E.disc()); f['logD']=math.log(abs(disc)); f['logN']=math.log(N); f['logj']=math.log(abs(float(E.j()))+1)
    f['hF']=float(pari.ellheight(E)); f['sgnD']=1 if disc>0 else -1
    om=E.omega(); tau=complex(om[1])/complex(om[0]); tau=tau.conjugate() if tau.imag<0 else tau
    f['tEx'],f['tEy']=redtau(tau)
    fac=pari.factor(N); bad=[int(p) for p in fac[0]]; ex=[int(e) for e in fac[1]]
    f['nbad']=len(bad); f['nadd']=sum(1 for e in ex if e>=2)
    e1=max(float(z.real()) for z in pari.polroots(pari(f'4*x^3+{a[0]**2+4*a[1]}*x^2+{2*(2*a[3]+a[0]*a[2])}*x+{a[2]**2+4*a[4]}'))) if disc>0 else None
    f['negg']=sum(1 for (x,y) in Bq if disc>0 and float(x)<e1-1e-9)
    f['noff']=sum(1-onE0(a,x,y,p) for (x,y) in Bq for p in bad)
    an=pari.ellan(E,10000); ap={p:int(an[p-1]) for p in primes}
    for p in small: f[f'a{p}']=ap[p]/math.sqrt(p)
    for X in (1000,10000):
        f[f'MN{X}']=sum(ap[p]*math.log(p)/p for p in primes if p<=X and p not in bad)
        f[f'EP{X}']=sum(math.log((p+1-ap[p])/p) for p in primes if p<=X and p not in bad)
    for p in small:
        if N%p==0: f[f'lm{p}']=''; f[f'z{p}']=''; continue
        red=[None if x.denominator%p==0 else (x.numerator*pow(x.denominator,-1,p)%p, y.numerator*pow(y.denominator,-1,p)%p) for (x,y) in Bq]
        S={None}; fr=[None]
        while fr:
            nf=[]
            for Pt in fr:
                for g in red:
                    if g is None: continue
                    Q=add(Pt,g,a,p)
                    if Q not in S: S.add(Q); nf.append(Q)
            fr=nf
        f[f'lm{p}']=math.log(len(S))-math.log(p+1-ap[p]); f[f'z{p}']=sum(1 for g in red if g is None)
    # p-adic Gram mod p (H-18 H184 convention) for p=3,5,7: good ordinary non-anomalous, basis not in E1
    for p in (3,5,7):
        f[f'pd{p}']=''; f[f'pc{p}']=''
        if N%p==0 or ap[p]%p==0 or (ap[p]-1)%p==0: continue
        if any(pari.denominator(Q[0])%p==0 for Q in Bv): continue
        try:
            signal.alarm(8)
            h1=pari.ellpadicheight(E,p,8,Bv[0])[0]; h2=pari.ellpadicheight(E,p,8,Bv[1])[0]
            hs=pari.ellpadicheight(E,p,8,pari.elladd(E,Bv[0],Bv[1]))[0]; hd=pari.ellpadicheight(E,p,8,pari.elladd(E,Bv[0],pari.ellneg(E,Bv[1])))[0]
            signal.alarm(0)
        except BaseException:
            signal.alarm(0); continue
        h12=(hs-hd)/4; vals=[h1,h12,h2]
        k=min(int(pari.valuation(v,p)) if v!=0 else 99 for v in vals)
        dt=h1*h2-h12*h12; detv=int(pari.valuation(dt,p)) if dt!=0 else 99
        f[f'pd{p}']=int(detv>2*k); f[f'pc{p}']=int(c%p==0)
    if hdr is None:
        hdr=list(f.keys())
        if os.path.getsize(OUT)==0: fo.write('\t'.join(hdr)+'\n')
    fo.write('\t'.join(str(f[k]) for k in hdr)+'\n'); fo.flush()
print('ok',IN)
