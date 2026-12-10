"""Same filters as b76_lambda.py, but over a list file 'name [coeffs]'. Usage: python3 b76_lambda_list.py r list shard nshards out"""
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(5 * 10**8, 3 * 10**9)
r = int(sys.argv[1]); lst = sys.argv[2]; shard = int(sys.argv[3]); ns = int(sys.argv[4]); out = sys.argv[5]
f = open(out, 'a')
for i, line in enumerate(open(lst)):
    if i % ns != shard: continue
    name, co = line.split(maxsplit=1)
    E = pari.ellinit(pari(co)); N = int(pari.ellglobalred(E)[0]); gr = pari.ellglobalred(E)
    tam = int(gr[2]); tors = int(pari.elltors(E)[0])
    for p in (5, 7, 11, 13):
        if N % p == 0: continue
        ap = int(pari.ellap(E, p))
        if ap % p in (0, 1) or tam % p == 0 or tors % p == 0: continue
        if len(pari.ellisomat(E, p, 1)[0]) > 1: continue
        try:
            lm = pari.ellpadiclambdamu(E, p)
        except cypari2.PariError as e:
            f.write(f"#ERR {name} {p} {str(e)[:60]}\n"); f.flush(); continue
        f.write(f"{name} {r} {p} {int(lm[0])} {int(lm[1])}\n"); f.flush()
