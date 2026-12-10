# J-03: Cremona ecdata (allbsd + degphi) -> for optimal curves, all (E,p) with p | #Sha_an, test p | m_E.
# usage: python3 -I cremona_vis.py CRDIR OUT.jsonl [mine.jsonl for cross-check]
import sys, os, json, glob, collections, cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)
crdir, out = sys.argv[1], sys.argv[2]
def fac(n):
    o, d = [], 2
    while d*d <= n:
        while n % d == 0: o.append(d); n //= d
        d += 1
    if n > 1: o.append(n)
    return sorted(set(o))
deg = {}
for f in sorted(glob.glob(crdir + "/degphi.*")):
    for l in open(f):
        t = l.split(); deg[(t[0], t[1])] = (t[2], int(t[3]))   # optimal curve number, degphi
rows = []
for f in sorted(glob.glob(crdir + "/allbsd.*")):
    for l in open(f):
        t = l.split()
        key = (t[0], t[1])
        if key not in deg or deg[key][0] != t[2]: continue
        r, tors, sha = int(t[4]), int(t[5]), round(float(t[-1]))
        rows.append((int(t[0]), t[0]+t[1]+t[2], t[3], r, tors, sha, deg[key][1]))
print("optimal curves", len(rows), "max N", max(x[0] for x in rows))
if len(sys.argv) > 3:
    mine = {json.loads(l)["name"]: json.loads(l) for l in open(sys.argv[3])}
    cr = {x[1]: x for x in rows}; mism = 0; n = 0
    for nm, m in mine.items():
        if nm in cr:
            n += 1
            if cr[nm][6] != m["moddeg"] or cr[nm][5] != round(m["sha"]) or cr[nm][3] != m["rank"]: mism += 1; print("MISMATCH", nm, cr[nm], m)
    print("cross-check vs own PARI computation:", n, "curves, mismatches", mism)
fo = open(out, "w")
stat = collections.defaultdict(lambda: [0, 0])
for (N, nm, ainv, r, tors, sha, md) in rows:
    if sha <= 1: continue
    ps = fac(sha); red = {}
    if any(p > 2 for p in ps):
        E = pari.ellinit(pari(ainv)); iso = [int(x) for x in pari.ellisomat(E)[1][0]]
    for p in ps:
        rd = (tors % p == 0) or (p > 2 and any(d % p == 0 for d in iso)) if p > 2 else None
        vis = md % p == 0
        b = "2" if p == 2 else ("3" if p == 3 else ("5" if p == 5 else ("7" if p == 7 else ">7")))
        stat[(r, b, rd)][0] += 1; stat[(r, b, rd)][1] += vis
        fo.write(json.dumps({"N": N, "name": nm, "rank": r, "sha": sha, "p": p, "moddeg": md, "red": rd, "vis": vis}) + "\n")
for k in sorted(stat, key=str):
    n, v = stat[k]; print("rank=%d p=%s red=%s  n=%d  p|m_E=%d  invisible=%d  frac_vis=%.4f" % (k[0], k[1], k[2], n, v, n-v, v/n))
