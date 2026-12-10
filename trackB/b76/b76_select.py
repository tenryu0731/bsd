"""List first curves of isogeny classes of given rank from PARI elldata files. Usage: python3 b76_select.py r Nmax dir > list"""
import sys, re
r = int(sys.argv[1]); Nmax = int(sys.argv[2]); d = sys.argv[3]
pat = re.compile(r'\["(\d+)([a-z]+)1",(\[[-\d,]+\]),(\[.*?\])\]')
for k in range(0, Nmax // 1000 + 1):
    s = open(f'{d}/ell{k}').read()
    for m in pat.finditer(s):
        N = int(m.group(1))
        if N > Nmax: continue
        gens = m.group(4)
        ng = 0 if gens == '[]' else gens.count('],[') + 1
        if ng == r:
            print(f"{m.group(1)}{m.group(2)}1 {m.group(3)}")
