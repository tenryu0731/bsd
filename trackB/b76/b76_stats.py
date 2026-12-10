import sys, math, collections
rows = []
for r in (1, 2, 3):
    import glob
    for fn in glob.glob(f'out/lambda_r{r}.txt') + glob.glob(f'out/lambda_r{r}_s*.txt'):
        for line in open(fn):
            if line.startswith('#'): continue
            n, rr, p, lam, mu = line.split(); rows.append((n, int(rr), int(p), int(lam), int(mu)))
print("total rows", len(rows))
odd = [x for x in rows if x[4] == 0 and (x[3] - x[1]) % 2]
low = [x for x in rows if x[3] < x[1]]
print("mu>0:", sum(1 for x in rows if x[4] > 0), " lambda-r odd (mu=0):", len(odd), odd[:5], " lambda<r:", len(low))
for r in (1, 2, 3):
    R = [x for x in rows if x[1] == r and x[4] == 0]
    if not R: continue
    exc = sum(1 for x in R if x[3] > r); exp = sum(1 / x[2] for x in R)
    curves = len(set(x[0] for x in R))
    # Poisson-ish CI on exc
    print(f"r={r}: curves={curves} pairs={len(R)} lambda>r: {exc}  expected(sum 1/p)={exp:.1f}  ratio={exc/exp:.2f}  ~2sigma band [{exp-2*math.sqrt(exp):.1f},{exp+2*math.sqrt(exp):.1f}]")
    for p in (5, 7, 11, 13):
        Rp = [x for x in R if x[2] == p]
        if Rp:
            e = sum(1 for x in Rp if x[3] > r)
            print(f"    p={p}: n={len(Rp)} f={e/len(Rp):.3f}  1/p={1/p:.3f}  dist(lambda-r)={dict(sorted(collections.Counter(x[3]-r for x in Rp).items()))}")

print("\npost hoc (not pre-registered): P(lambda-r = 2) at p >= 7 vs model leading term (1/p)(1-1/p)")
for r in (1, 2, 3):
    for p in (7, 11, 13):
        R = [x for x in rows if x[1] == r and x[2] == p and x[4] == 0]
        if R:
            e = sum(1 for x in R if x[3] - r == 2)
            print(f"  r={r} p={p}: {e}/{len(R)} = {e/len(R):.3f}  model {(1/p)*(1-1/p):.3f}")
    R = [x for x in rows if x[1] == r and x[4] == 0]
    pm1 = sum(1 for x in R if (x[3]-r) == x[2]-1)
    print(f"  r={r}: lambda-r = p-1 exactly: {pm1}/{len(R)}")
