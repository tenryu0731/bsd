# D-04: 3-adic Gram matrix mod 3 (D-03/H-18 convention: k = min valuation of entries, degenerate iff v(det) > 2k)
# basis = real-LLL-reduced generators; also kernel line relative to LLL basis.
# usage: python3 padic.py in.tsv out.tsv
import cypari2, sys, signal, os
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.default("nbthreads",1)
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM,_h)
p=3; PREC=10
IN,OUT=sys.argv[1:3]
done=set()
if os.path.exists(OUT):
    for l in open(OUT): done.add(l.split('\t')[0])
fo=open(OUT,'a')
for line in open(IN):
    f=line.rstrip('\n').split('\t')
    key=f[0]
    if key in done: continue
    a=[int(x) for x in f[11].split(',')]; E=pari.ellinit(a)
    a3=int(pari.ellap(E,3))
    if int(f[1])%3==0 or a3%3 in (0,1): fo.write(f'{key}\tSKIP\n'); fo.flush(); continue
    P=[pari('['+g+']') for g in f[10].split(';')]
    G=pari.ellheightmatrix(E,P); U=pari.qflllgram(G); Bv=[pari.ellmul(E,P[0],U[0,j]) if False else None for j in range(2)]
    # LLL basis v_j = sum_i U[i,j] P_i
    Bv=[]
    for j in range(2):
        Q=pari.elladd(E,pari.ellmul(E,P[0],U[0,j]),pari.ellmul(E,P[1],U[1,j])); Bv.append(Q)
    z=sum(1 for Q in Bv if int(pari.denominator(Q[0]))%p==0)
    try:
        signal.alarm(60)
        h1=pari.ellpadicheight(E,p,PREC,Bv[0])[0]; h2=pari.ellpadicheight(E,p,PREC,Bv[1])[0]
        hs=pari.ellpadicheight(E,p,PREC,pari.elladd(E,Bv[0],Bv[1]))[0]; hd=pari.ellpadicheight(E,p,PREC,pari.elladd(E,Bv[0],pari.ellneg(E,Bv[1])))[0]
        signal.alarm(0)
    except BaseException as e:
        signal.alarm(0); fo.write(f'{key}\tTIMEOUT\n'); fo.flush(); continue
    h12=(hs-hd)/4; vals=[h1,h12,h2]
    vv=[int(pari.valuation(v,p)) if v!=0 else 99 for v in vals]; k=min(vv)
    dt=h1*h2-h12*h12; detv=int(pari.valuation(dt,p)) if dt!=0 else 99
    deg=int(detv>2*k)
    ker=''
    if deg:
        g=[int(pari.lift(pari.Mod(v*pari(p)**(-k),p))) for v in vals]  # g11,g12,g22 mod p
        # kernel vector (x,y): g11 x + g12 y = 0, g12 x + g22 y = 0
        for (x,y) in [(1,0),(0,1),(1,1),(1,2)]:
            if (g[0]*x+g[1]*y)%p==0 and (g[1]*x+g[2]*y)%p==0: ker=f'{x}{y}'; break
    fo.write('\t'.join(map(str,[key,f[9],f[5],f[3],z,vv[0],vv[1],vv[2],k,detv,deg,ker]))+'\n'); fo.flush()
print('ok')
