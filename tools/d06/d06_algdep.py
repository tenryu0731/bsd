# D-06（2026-12-03）：ランク 2 の E/ℚ の p 進高さの比 ρ₁ = h(P₁,P₂)/h(P₁,P₁)、ρ₂ = h(P₂,P₂)/h(P₁,P₁) が
# 次数 ≤ 4 の小さい代数的数かを algdep（p 進の格子簡約）で試す。予測は log/D.md D40（計算前に登録）。
# 使い方：python3 d06_algdep.py DIGITS [SEED]   （DIGITS = p 進精度の 10 進桁数の目安）
import sys, math, random, cypari2
sys.path.insert(0, __file__.rsplit('/', 1)[0] + '/../padic')
from padic_safe import height_matrix, canonical_height, to_min
pari = cypari2.Pari(); pari.allocatemem(4 * 10**9)
DIGITS = int(sys.argv[1]) if len(sys.argv) > 1 else 400
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
CAND = {  # Cremona の a 不変量（ラベルは目印。導手は計算して表示し、ellrank = 2 の曲線だけ使う）
 '389a1': [0,1,1,-2,0], '433a1': [1,0,0,0,1], '446d1': [1,-1,0,-4,4], '563a1': [1,1,1,-15,16],
 '643a1': [1,0,0,-4,3], '655a1': [1,-1,1,-3,2], 'N25384': [0,0,0,-14,17], '681c1': [1,1,0,-1,0],
 '707a1': [1,1,1,-9,8], '709a1': [0,1,1,-2,1], '718b1': [1,-1,0,-3,3],
}
NCURVES, NPRIMES = 6, 4

def relprec(x, p):
    return int(pari.padicprec(x, p)) - int(pari.valuation(x, p))

def unitize(x, p):
    # 代数性は x ↔ 1/x で不変。負の付値なら逆数にする（algdep の格子を x の整数性に合わせる）
    return 1 / x if int(pari.valuation(x, p)) < 0 else x

def coef_height(P):
    return max(abs(int(c)) for c in pari.Vec(P))

def best_dep(x, d, p):
    """次数 d の algdep。(多項式, H, q, 合格) を返す。q = log H / (prec·log p/(d+1))。"""
    x = unitize(x, p); prec = relprec(x, p) + max(0, int(pari.valuation(x, p)))
    P = pari.algdep(x, d)
    if P == 0: return (P, 0, 0.0, False)
    # 既約因子で x を最もよく消すものを採る
    fac = pari.factor(P)[0]
    best = None
    for f in fac:
        v = pari.subst(pari.lift(f) if False else f, 'x', x)
        val = int(pari.valuation(v, p)) if v != 0 else 10**9
        if best is None or val > best[1]: best = (f, val)
    f = best[0]; H = coef_height(f); dd = int(pari.poldegree(f))
    q = math.log(max(H, 2)) / (prec * math.log(p) / (d + 1))
    ok = (dd >= 1) and best[1] >= prec - 2 and H**(2*(d+1)) * 100**(2*(d+1)) <= p**prec
    return (f, H, q, ok)

def recover(x, p, dmax=4):
    """次数 1..dmax で合格した最初の多項式を返し、精度 3/4 で同じ多項式が出るかも確かめる。"""
    res = []
    for d in range(1, dmax + 1):
        f, H, q, ok = best_dep(x, d, p)
        stable = None
        if ok:
            prec = relprec(x, p); x34 = x + pari('O(%d^%d)' % (p, int(pari.valuation(x, p)) + (3 * prec) // 4))
            f2, H2, q2, ok2 = best_dep(x34, d, p)
            stable = ok2 and (f2 == f or f2 == -f)
        res.append((d, str(f) if ok else '-', H, round(q, 3), ok and bool(stable)))
    return res

def hit(res): return [r for r in res if r[4]]

def control_alg(p, prec, rng):
    """ℚ_p に単根を持つ既約多項式（次数 2〜4、係数 ≤ 10）の根を精度 prec に切ったもの。"""
    out = []
    for d in (2, 3, 4):
        for _ in range(2000):
            c = [rng.randint(-10, 10) for _ in range(d)] + [1]
            f = pari.Pol(c[::-1])
            if not pari.polisirreducible(f) or int(pari.poldegree(f)) != d: continue
            if int(pari.valuation(pari.poldisc(f), p)) != 0: continue
            rts = pari.polrootspadic(f, p, prec + 5)
            if len(rts) == 0: continue
            out.append((d, str(f), rts[0] + pari('O(%d^%d)' % (p, prec)))); break
    return out

def main():
    rng = random.Random(SEED)
    lines = []; summary = dict(rho=0, rho_hit=0, pos=0, pos_hit=0, rat=0, rat_hit=0, neg=0, neg_hit=0, joint=0, joint_hit=0)
    qs = []
    ncur = 0
    for lab, a in CAND.items():
        if ncur >= NCURVES: break
        E0 = pari.ellinit(a); E, _, _ = to_min(pari, E0)
        gr = pari.ellglobalred(E); N = int(gr[0]); tam = int(gr[2])
        rk = pari.ellrank(E)
        if int(rk[0]) != 2 or int(rk[1]) != 2 or len(rk[3]) != 2:
            lines.append(f'# {lab} N={N} skip ellrank={rk[0]},{rk[1]}'); continue
        G = pari.ellsaturation(E, rk[3], 1000)
        G = pari.ellLLLbasis(E, G) if hasattr(pari, 'ellLLLbasis') else G
        P1, P2 = G[0], G[1]
        ntors = int(pari.elltors(E)[0]); ncur += 1
        lines.append(f'# {lab} N={N} prod_c={tam} tors={ntors} P1={P1} P2={P2}')
        np_ = 0
        for p in pari.primes(40)[2:]:
            p = int(p)
            if np_ >= NPRIMES: break
            ap = int(pari.ellap(E, p))
            if N % p == 0 or tam % p == 0 or ap % p == 0 or ntors % p == 0 or (ap - 1) % p == 0: continue
            np_ += 1
            n = int(math.ceil(DIGITS / math.log10(p)))
            H = height_matrix(pari, E, p, n, G)
            h11, h12, h22 = H[0][0], H[0][1], H[1][1]
            rho1, rho2 = h12 / h11, h22 / h11
            prec = min(relprec(rho1, p), relprec(rho2, p))
            for nm, x in (('rho1', rho1), ('rho2', rho2), ('delta', rho2 - rho1**2)):
                res = recover(x, p)
                if nm != 'delta':
                    summary['rho'] += 1; summary['rho_hit'] += bool(hit(res)); qs += [r[3] for r in res]
                lines.append(f'{lab} p={p} n={n} {nm} v={int(pari.valuation(x,p))} prec={relprec(x,p)} ' + ' '.join(f'd{r[0]}:H=10^{math.log10(max(r[2],1)):.1f},q={r[3]},{"HIT "+r[1] if r[4] else "no"}' for r in res))
            # 同じ体の中の関係 ρ₂ ∈ ℚ(ρ₁)（次数 ≤ 3）
            v = pari.lindep([rho2, 1, rho1, rho1**2, rho1**3])
            Hj = max(abs(int(c)) for c in v) if len(v) else 0
            okj = len(v) and Hj > 0 and pari.valuation(sum(int(c)*y for c, y in zip(v, [rho2,1,rho1,rho1**2,rho1**3])), p) >= prec - 2 and Hj**10 * 100**10 <= p**prec
            summary['joint'] += 1; summary['joint_hit'] += bool(okj)
            lines.append(f'{lab} p={p} joint rho2 in Q(rho1): H=10^{math.log10(max(Hj,1)):.1f} q={math.log(max(Hj,2))/(prec*math.log(p)/5):.3f} {"HIT "+str(v) if okj else "no"}')
            # 陽性対照（有理数、高さの経路を通す）
            c_a = (canonical_height(pari, E, p, n, pari.elladd(E, pari.ellmul(E, P1, 2), P2), P1) - h12) / h11
            c_b = (canonical_height(pari, E, p, n, pari.elladd(E, P1, P2)) - 2*h12 - h22) / h11
            for want, c in ((2, c_a), (1, c_b)):
                res = recover(c, p, 1); ok = bool(hit(res)) and pari.Pol(res[0][1]) in (pari.Pol(f'x-{want}'), pari.Pol(f'-x+{want}'))
                summary['rat'] += 1; summary['rat_hit'] += ok
            # 陽性対照（代数的数、ρ と同じ精度）
            for d, f, al in control_alg(p, prec, rng):
                al = al * pari(rng.choice([1, 2, 3, 5])) / pari(rng.choice([1, 7, 11]))  # 有理変換（主多項式でなくなる）
                res = recover(al, p); ok = bool(hit(res)) and any(r[0] == d for r in hit(res))
                summary['pos'] += 1; summary['pos_hit'] += ok
                lines.append(f'{lab} p={p} control deg{d} {f}: {"OK "+hit(res)[0][1] if ok else "MISS "+str(res)}')
            # 陰性対照
            for _ in range(20):
                z = sum(rng.randrange(p) * pari(p)**k for k in range(prec)) + pari('O(%d^%d)' % (p, prec))
                if int(pari.valuation(z, p)) > 0: z = z + 1
                res = recover(z, p)
                summary['neg'] += 1; summary['neg_hit'] += bool(hit(res)); qs_neg = [r[3] for r in res]
                lines.append(f'{lab} p={p} neg q=' + ','.join(str(r[3]) for r in res) + (' HIT' if hit(res) else ''))
        lines.append(f'# {lab} primes used {np_}')
    lines.append('# SUMMARY ' + str(summary))
    lines.append(f'# q(rho) min={min(qs):.3f} max={max(qs):.3f}')
    print('\n'.join(lines))

main()
