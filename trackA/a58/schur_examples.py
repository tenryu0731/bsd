# A-58 stage 2 (1): local Schur indices of the faithful 2-dim rep rho of Dic_n (Q8 = Dic_2).
# Schur algebra of rho = cyclic algebra (Q(z_2n)/Q(z_2n)^+, conj, -1) = quaternion algebra (t^2-4, -1)_F,
# F = Q(t), t = z + 1/z. Local index of rho over Q_p = local index of the algebra at a place of F over p.
import cypari2
gp = cypari2.Pari(); gp.allocatemem(10**9)
print("== Schur algebra of the faithful 2-dim rho of Dic_n: places where the local index is 2 ==")
for n in range(2, 31):
    m = 2*n
    gp(f"mp = minpoly(Mod(x+1/x, polcyclo({m}))); F = nfinit(subst(mp, x, y))")
    deg = int(gp("poldegree(F.pol)"))
    bad = []
    for p in [int(q) for q in gp(f"factor(2*{m})[,1]~")]:
        prs = gp(f"idealprimedec(F, {p})")
        hs = [int(gp(f"nfhilbert(F, y^2-4, -1, idealprimedec(F,{p})[{i}])")) for i in range(1, len(prs)+1)]
        if any(h == -1 for h in hs):
            bad.append((p, hs.count(-1), len(hs)))
    # real places: every real embedding has t in (-2,2), so t^2-4<0 and -1<0: ramified (if F totally real)
    nreal = int(gp("F.r1"))
    tot = sum(b[1] for b in bad) + nreal
    print(f"Dic_{n:2d} (|G|={4*n:3d}): [F:Q]={deg:2d}  real ramified {nreal}/{deg}  finite ramified (p, #ram, #places): {bad}  parity ok: {tot % 2 == 0}")
