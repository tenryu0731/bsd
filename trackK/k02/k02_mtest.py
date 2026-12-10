# K-02 反証試験：ord_m L_p >= dim Sel_p の予言（log/K.md K4 の R2）
# 使い方: python3 k02_mtest.py N1 N2 out.jsonl   （elldata を /tmp/elld/data に置く）
import sys, json, cypari2
P = cypari2.Pari(); P.allocatemem(2*10**9)
P('default(datadir,"/tmp/elld/data")'); P('default(realprecision,38)')
N1, N2, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
MODE = sys.argv[4] if len(sys.argv) > 4 else 'all'   # 'sha': r=0 で p^2 | Sha の p だけ
PRIMES = [3,5,7,11,13]
NPREC = 6
f = open(out, 'a')
def vp(x, p):
    return int(P(f'my(z={x}); if(z==0, 99, valuation(z,{p}))'))
P('vser(S,i,p)=my(c=iferr(polcoef(S,i),e,"none")); if(c=="none", [-1,-1], if(c==0, [99, padicprec(c,p)], [valuation(c,p), padicprec(c,p)]))')
curves = P(f'my(L=List()); forell(e,{N1},{N2}, listput(L,[e[1],e[2]]), 1); Vec(L)')
for c in curves:
    name, ai = str(c[0]), c[1]
    P(f'E=ellinit({ai});'); N = int(P('ellglobalred(E)[1]'))
    w = int(P('ellrootno(E)'))
    try:
        ar = P('ellanalyticrank(E)')
    except Exception as e:
        continue
    r = int(ar[0])
    if MODE == 'sha' and r != 0: continue
    if MODE == 'pos' and r == 0: continue   # 'pos': r = 1, 2 だけ、全ての p
    Lr = P(f'{ar[1]}/factorial({r})')
    if r > 2: continue
    if r == 0:
        R = P('1')
    else:
        g = P(f'ellsearch("{name}")[3]')
        if len(g) != r: continue
        R = P(f'matdet(ellheightmatrix(E,{g}))')
    sha = P(f'round({Lr}/(ellbsd(E)*{R}))')
    shaerr = float(P(f'abs({Lr}/(ellbsd(E)*{R}) - {sha})'))
    tam = int(P('elltamagawa(E)')); tors = int(P('elltors(E)[1]'))
    isodeg = [int(x) for x in P('my(M=ellisomat(E)); if(type(M)=="t_VEC", Set(concat(Vec(M[2]))), [1])')]
    plist = PRIMES if MODE in ('all', 'pos') else [int(q) for q in P(f'my(s={sha}); if(s<=1,[],select(q->q>2 && s%(q^2)==0, factor(s)[,1]~))')]
    for p in plist:
        if N % p == 0: continue
        ap = int(P(f'ellap(E,{p})'))
        if ap % p == 0 or ap % p == 1: continue      # ordinary, non-anomalous
        if tam % p == 0 or tors % p == 0: continue
        if any(d % p == 0 for d in isodeg): continue  # rho-bar irreducible
        try:
            P(f'Xm=msfromell(E,1); PM=mspadicinit(Xm[1],{p},{8 if p==3 else NPREC},0); mu=mspadicmoments(PM,Xm[2]); S=mspadicseries(mu);')
        except Exception as e:
            continue
        coeffs = [[int(t) for t in P(f'vser(S,{i},{p})')] for i in range(0, r+4)]
        # ord_T and ord_m (only trustworthy where precision suffices)
        rec = dict(name=name, N=int(N), r=r, w=w, sha=int(sha), shaerr=shaerr, p=p, ap=ap, coeffs=coeffs)
        f.write(json.dumps(rec) + '\n'); f.flush()
