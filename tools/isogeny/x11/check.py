# X-11 stage-1 sanity check (point side only): functoriality of NT and canonical p-adic heights under an
# ell-isogeny, isotropy of the phi-hat line mod ell, anomaly of p = ell. No L-side computation.
import sys, re, json, collections
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9); pari.default("realprecision", 60)
PREC = 8
files = sys.argv[1:]
cls = collections.defaultdict(list)
for fn in files:
    for line in open(fn):
        t = line.split()
        if len(t) < 6 or int(t[4]) != 2: continue
        pts = re.findall(r'\[(-?\d+):(-?\d+):(-?\d+)\]', ' '.join(t[5:]))
        cls[(int(t[0]), t[1])].append((int(t[2]), t[3], pts[:2]))
cls = {k: v for k, v in cls.items() if len(v) >= 2}
def pts_of(E, pts): return [[pari(X)/pari(Z), pari(Y)/pari(Z)] for X, Y, Z in pts]
def val(x):
    x = pari(x)
    return 10**6 if x == 0 else int(pari.valuation(x, pari.variable(x)) if False else pari.valuation(x, PP))
out = []; st = collections.Counter()
for (N, c), cur in sorted(cls.items()):
    curves = {k: (pari.ellinit(pari(ai)), pts) for k, ai, pts in cur}
    for k1 in curves:
        E1, p1 = curves[k1]
        for ell in (3, 5, 7):
            try: iso = pari.ellisomat(E1, ell)
            except Exception: continue
            L, M = iso[0], iso[1]
            for j in range(1, len(L)):
                if int(M[0][j]) != ell: continue
                Ej = pari.ellinit(L[j][0]); f = L[j][1]
                for k2 in curves:
                    if k2 == k1: continue
                    E2, p2 = curves[k2]
                    u = pari.ellisisom(Ej, E2)
                    if u == 0: continue
                    P1 = pts_of(E1, p1); P2 = pts_of(E2, p2)
                    img = [pari.ellchangepoint(pari.ellisogenyapply(f, P), u) for P in P1]
                    H2 = pari.ellheightmatrix(E2, P2)
                    B = pari.matrix(2, 2, [pari.ellheight(E2, img[a], P2[b]) for a in range(2) for b in range(2)])
                    A = (H2**-1 * B.mattranspose())  # columns: coords of phi(P1_a) in basis P2 (mod torsion)
                    A = pari.matrix(2, 2, [pari.round(A[r,s]) for r in range(2) for s in range(2)])
                    H1 = pari.ellheightmatrix(E1, P1)
                    errNT = float(pari.norml2(A.mattranspose()*H2*A - ell*H1))
                    detA = int(pari.matdet(A))
                    rec = dict(N=N, c=c, k1=k1, k2=k2, ell=ell, A=str(A), detA=detA, errNT=errNT,
                               ss=bool(pari.ellglobalred(E1)[0] == pari.factorback([q for q in pari.factor(N)[0]])),
                               ap=int(pari.ellap(E1, ell)), ellN=(N % ell == 0))
                    st['pairs'] += 1
                    if not rec['ellN'] and rec['ap'] % ell != 0:
                        rec['anom'] = (rec['ap'] % ell == 1)
                        try:
                            global PP
                            PP = ell
                            s2 = pari.ellpadics2(E1, ell, PREC); s2b = pari.ellpadics2(E2, ell, PREC)
                            m1 = pari.ellpadicheightmatrix(E1, ell, PREC, P1); m2 = pari.ellpadicheightmatrix(E2, ell, PREC, P2)
                            Hp1 = m1[0] - s2*m1[1]; Hp2 = m2[0] - s2b*m2[1]
                            D = A.mattranspose()*Hp2*A - ell*Hp1
                            rec['vD'] = min(val(D[r,s]) for r in range(2) for s in range(2))
                            rec['vH1'] = min(val(Hp1[r,s]) for r in range(2) for s in range(2))
                            # phi-hat line in E1(Q)/ell: phihat(y) = ell*A^{-1} y
                            Ah = ell * A**-1
                            cols = [[int(Ah[r,s]) % ell for r in range(2)] for s in range(2)]
                            nz = [v for v in cols if any(v)]
                            rec['dimline'] = 0 if not nz else (1 if all((v[0]*nz[0][1]-v[1]*nz[0][0]) % ell == 0 for v in nz) else 2)
                            if rec['dimline'] == 1:
                                w = pari.vector(2, nz[0]).mattranspose() if False else pari.matrix(2, 1, nz[0])
                                q = (w.mattranspose()*Hp1*w)[0][0]
                                rec['vq'] = val(q)  # valuation of H_ell(w,w); isotropic for Htilde=H/ell mod ell iff vq >= vH1min+... reported raw
                        except Exception as e:
                            rec['perr'] = str(e)[:80]
                    out.append(rec)
json.dump(out, open('check.json', 'w'))
print(dict(st), flush=True)
