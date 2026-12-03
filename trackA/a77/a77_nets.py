"""A-77 part 2: N4 (B-67 graded 3-direction net, bordered-Pfaffian rank on Sel(E/Q)^* and parity) and
N5 (degree ceiling).  Predictions: log/A.md A800 (recorded before running)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from a77_halves import *

def graded_net(dims, dirs):
    """dims = (a,b,c,d) for components (1, chi_K, chi_K', chi_F) labelled by (0,0),(1,0),(0,1),(1,1);
    dirs = list of characters (0,0),(1,0),(0,1): a direction of character chi pairs component g with g+chi."""
    labs = [(0, 0), (1, 0), (0, 1), (1, 1)]
    off = [0]; [off.append(off[-1] + k) for k in dims]; n = off[-1]
    mats = []
    for ch in dirs:
        M = [[0]*n for _ in range(n)]
        for gi, g in enumerate(labs):
            hi = labs.index(((g[0]+ch[0]) % 2, (g[1]+ch[1]) % 2))
            if hi < gi: continue
            if hi == gi:
                S = skew(dims[gi])
                for i in range(dims[gi]):
                    for j in range(dims[gi]): M[off[gi]+i][off[gi]+j] = S[i][j]
            else:
                for i in range(dims[gi]):
                    for j in range(dims[hi]):
                        v = rnd(); M[off[gi]+i][off[hi]+j] = v; M[off[hi]+j][off[gi]+i] = (-v) % Q
        mats.append(M)
    return mats, n, off

if __name__ == '__main__':
    print("== N4 graded net (weight, chi_K, chi_K'): (a,b,c,d) | dim U∩Sel(E/Q) | rank beta on Sel(E/Q)^* | parity ok | monomial bound | partner bound corank+b+c | min of bounds")
    bad_rank = bad_par = bad_bnd = eq = tot = 0
    for dims in [(3,2,2,0),(5,2,2,0),(6,3,3,1),(2,1,1,1),(4,1,1,1),(5,1,1,0),(7,2,2,0),(7,4,4,0),(9,2,2,0),(9,3,3,0),(8,3,3,1),(11,4,4,0),(5,3,1,0),(6,2,1,0),(4,4,4,1)]:
        if sum(dims) % 2 == 0: continue
        a = dims[0]
        mats, n, off = graded_net(dims, [(0, 0), (1, 0), (0, 1)])
        m = (n - 1)//2
        phi = lambda p: lin(mats, p)
        U = span_U(phi, 3, n)
        dU1 = rank([u[:a] for u in U])
        rb, pts, Ms = beta_rank(phi, 3, n, [unit(n, i) for i in range(a)], comb(m+2, 2) + 6)
        # parity: Pf_lam(x,-y,z) = (-1)^(b+d) Pf_lam(x,y,z), z likewise with (-1)^(c+d)
        sy = (-1)**(dims[1]+dims[3]); sz = (-1)**(dims[2]+dims[3]); par = True
        for p in pts[:3]:
            for i in range(min(a, 3)):
                l = unit(n, i); v = bordered(phi(p), l)
                vy = bordered(phi([p[0], (-p[1]) % Q, p[2]]), l); vz = bordered(phi([p[0], p[1], (-p[2]) % Q]), l)
                par &= (vy == (sy*v) % Q) and (vz == (sz*v) % Q)
        jy, kz = (dims[1]+dims[3]) % 2, (dims[2]+dims[3]) % 2
        mb = sum(1 for (i, j, k) in monos(3, m) if j % 2 == jy and k % 2 == kz)
        pb = (a % 2) + dims[1] + dims[2]
        bound = min(a, mb, pb)
        tot += 1; bad_rank += (rb != dU1); bad_par += (not par); bad_bnd += (dU1 > bound); eq += (dU1 == bound)
        print(f"  {dims} n={n}: dimU1={dU1} rank beta|1={rb} parity:{par} mono={mb} partner={pb} min={bound}" + ("" if dU1 == bound else "  <")) 
        sys.stdout.flush()
    print(f"  rank mismatches {bad_rank}/{tot}, parity failures {bad_par}/{tot}, bound violations {bad_bnd}/{tot}, equality {eq}/{tot}")
    print("== N5 degree ceiling: d variables, homogeneous degree e skew forms, n=2m+1: dim U vs min(n, C(e*m+d-1, d-1))")
    bad = tot = 0
    for d, e in [(2, 1), (2, 2), (2, 3), (3, 1), (4, 1), (3, 2)]:
        row = []
        for m in range(1, 6):
            n = 2*m + 1
            ms = monos(d, e); mats = [skew(n) for _ in ms]
            phi = lambda p: phi_at(mats, ms, p)
            dU = rank(span_U(phi, d, n)); pred = min(n, comb(e*m + d - 1, d - 1))
            tot += 1; bad += (dU != pred); row.append(f"n={n}:{dU}/{pred}")
        print(f"  d={d} e={e}: " + " ".join(row)); sys.stdout.flush()
    print(f"  mismatches {bad}/{tot}")
