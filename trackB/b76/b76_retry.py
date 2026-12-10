"""Retry (name p) pairs with a larger PARI stack. Usage: python3 b76_retry.py list shard nshards out"""
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9, 7 * 10**9)
lst, sh, ns, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
f = open(out, 'a')
for i, line in enumerate(open(lst)):
    if i % ns != sh: continue
    name, p = line.split(); p = int(p)
    E = pari.ellinit(pari(f'ellsearch("{name}")')[1])
    try:
        lm = pari.ellpadiclambdamu(E, p)
        f.write(f"{name} 3 {p} {int(lm[0])} {int(lm[1])}\n")
    except cypari2.PariError as e:
        f.write(f"#ERR2 {name} {p} {str(e)[:50]}\n")
    f.flush()
