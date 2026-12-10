# W-01: smallest p-admissible primes for (E, K) (Howard Def 3.1.1 / Kim 2203.12161 §2.4)
# l admissible for p: l not dividing N*p, l inert in K, l != +-1 mod p, a_l == eps*(l+1) mod p, eps = +-1
import sys, math, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**8, silent=True)
E = pari.ellinit([0,1,1,-2,0])  # 389a1
N = 389; D = -7
assert pari.kronecker(D, N) == 1  # Heegner hypothesis for N prime
P = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
LMAX = 2*10**6
pr = [int(q) for q in pari.primes([2, LMAX])]
ap = {}
def a(l):
    if l not in ap: ap[l] = int(pari.ellap(E, l))
    return ap[l]
rows = []
for p in [int(x) for x in pari.primes([5, P])]:
    if p == N: continue
    found = []
    for l in pr:
        if l == p or N % l == 0: continue
        if pari.kronecker(D, l) != -1: continue
        if (l - 1) % p == 0 or (l + 1) % p == 0: continue
        al = a(l)
        if (al - (l+1)) % p == 0 or (al + (l+1)) % p == 0:
            found.append(l)
            if len(found) == 3: break
    rows.append((p, found))
bad = [(p,f) for p,f in rows if f and f[0] < (math.sqrt(p)-1)**2]
ratios = sorted(f[0]/(p*math.log(p)) for p,f in rows if f)
below = sum(1 for p,f in rows if f and f[0] < p)
big = [(p,f) for p,f in rows if p >= 50 and len(f)==3 and N*(f[0]-1)*(f[1]-1)*(f[2]-1)/12 < 1e6]
print("primes tested", len(rows), "missing", sum(1 for p,f in rows if len(f)<3))
print("(1) violations of l_min >= (sqrt p -1)^2:", bad[:5])
print("(2) median l_min/(p log p): %.3f  quartiles %.3f %.3f" % (ratios[len(ratios)//2], ratios[len(ratios)//4], ratios[3*len(ratios)//4]))
print("(3) fraction with l_min < p: %.3f" % (below/len(rows)))
print("(4) p>=50 with class-set lower bound < 1e6:", big[:5])
for p,f in rows[:12]+rows[-5:]: print(p, f, "mass>=%.3g" % (N*math.prod(l-1 for l in f)/12 if len(f)==3 else 0))
