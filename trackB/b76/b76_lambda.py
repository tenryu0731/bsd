"""B-76 stage 3: falsification test of the geometric-conditioning P-less orthogonal model.
For Cremona optimal-ish curves (first curve of each isogeny class) of rank r in {1,2,3},
and p in {5,7,11,13} good ordinary non-anomalous, p not dividing Tamagawa*torsion, no rational p-isogeny,
compute (lambda, mu) of the p-adic L-function (PARI ellpadiclambdamu, analytic side).
Output one line per (curve,p): name r p lambda mu
Usage: python3 b76_lambda.py r maxcount Nmax out
Requires PARI elldata installed (see handoff).
"""
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
r_want = int(sys.argv[1]); maxcount = int(sys.argv[2]); Nmax = int(sys.argv[3]); out = sys.argv[4]
PS = [5, 7, 11, 13]
done = set()
try:
    for line in open(out):
        done.add(line.split()[0])
except FileNotFoundError:
    pass
f = open(out, 'a')
count = len(done)
N = 11
while count < maxcount and N <= Nmax:
    curves = pari(f'ellsearch({N})')
    for c in curves:
        name = str(c[0])
        if not name.endswith('1') or name[-2].isdigit():
            continue
        # first curve of the class: label like 5077a1
        if len(c[2]) != r_want or name in done:
            continue
        E = pari.ellinit(c[1])
        gr = pari.ellglobalred(E)
        tam = int(gr[2]); tors = int(pari.elltors(E)[0])
        for p in PS:
            if N % p == 0: continue
            ap = int(pari.ellap(E, p))
            if ap % p in (0, 1): continue
            if tam % p == 0 or tors % p == 0: continue
            iso = pari.ellisomat(E, p, 1)
            if len(iso[0]) > 1: continue
            lm = pari.ellpadiclambdamu(E, p)
            f.write(f"{name} {r_want} {p} {int(lm[0])} {int(lm[1])}\n"); f.flush()
        done.add(name); count += 1
        if count >= maxcount: break
    N += 1
f.close()
