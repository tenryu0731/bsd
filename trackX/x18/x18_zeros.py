# X-18: 族の切断の p 進正則化子 R_p(tau) の零点を剰余円板ごとに Mahler 補間で求め、有理性を判定する。
# 予測は log/X.md X260（計算前に記録）。
# 方法：円板 tau ≡ tau0 (mod p) を tau = tau0 + s*p*k (k ∈ Z_p, s は補助の法 2 か 3) と書き、
#   k = 0..K-1 の小さい整数ファイバーで pari の ellpadicregulator を計算（真の値）。
#   切断と和が全ての l ≠ p で整かつ非特異な還元を持つ（族ごとに確認済みの合同条件）ので、
#   R_p は k の解析関数（Wuthrich 2004）。Mahler 係数 c_j = Δ^j g(0) の減衰で解析性を数値で確かめ、
#   冪基底に直して Strassmann の数と Z_p の根を出す。
import cypari2, sys, json, math, time
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
FAM = {
 # name: (a-invariants(tau), sections(tau), aux modulus s, allowed tau mod s)
 # 条件：切断と和 P_i + P_j が全ての l != p で整かつ非特異な還元（X260 の設計、各族で手計算で確認）
 'F1': (lambda t: [1, t, 1, -1-t, 0], lambda t: [[0,0],[1,0]], 2, [1]),            # B-33 の族、tau 奇数
 'F2': (lambda t: [0, t, 1, -1-t, 0], lambda t: [[0,0],[1,0]], 1, [0]),            # a1=0 版、全ての tau
 'F3': (lambda t: [t, 3-t, 1, t-4, 0], lambda t: [[0,0],[1,0],[-1,2]], 6, [0, 4]), # ランク 3、tau ≡ 0,4 (mod 6)
 'F4': (lambda t: [1, (t*t+3*t-6)//2, 1, -1-(t*t+3*t-6)//2, 0],
        lambda t: [[0,0],[1,0],[2,t]], 4, [0]),                                    # F1 の 2 次の底変換＋第 3 の切断、tau ≡ 0 (mod 4)
}
import os
CHK = int(os.environ.get("X18_CHECK_DIGITS", "11"))  # 検算で根を切る桁（F4 の p=11,13 は 4：大きい判別式の素因数分解を避ける）
K = int(sys.argv[2]) if len(sys.argv) > 2 else 100
N = int(sys.argv[3]) if len(sys.argv) > 3 else 170
PRIMES = [3, 5, 7, 11, 13]

def E_(name, t): return pari.ellinit(FAM[name][0](t))

def reg(name, t, p, n):
    # 注意（X-18 で発見）：pari 2.19.1 の ellpadicregulator / ellpadicheightmatrix / ellpadics2 は
    # 簡約された最小モデル以外では平行移動 x -> x + r に依存する（正準でない）。必ず最小モデルに移して計算する。
    E = E_(name, t)
    ch = pari.ellglobalred(E)[1]
    Em = pari.ellchangecurve(E, ch)
    Pm = [pari.ellchangepoint(Q, ch) for Q in FAM[name][1](t)]
    return pari.ellpadicregulator(Em, p, n, Pm)

def disc_setup(name, p, r):
    a, P, s, ok = FAM[name]
    s_eff = s
    while s_eff % p == 0: s_eff //= p
    # tau0 ≡ r (mod p), tau0 mod s ∈ ok。s の p 部分は p^1 以下を仮定（円板の中で一定）
    assert (s // s_eff) in (1, p)
    cands = [t for t in range(r, r + p * s + 1, p) if t % s in ok]
    if not cands: return None
    tau0 = cands[0]
    E = E_(name, tau0)
    D = int(E[11])
    if D % p == 0: return ('bad', tau0, s_eff)
    ap = int(pari.ellap(E, p))
    if ap % p == 0: return ('ss', tau0, s_eff)
    return ('ord', tau0, s_eff)

def run_disc(name, p, tau0, s):
    vals = []
    for k in range(K):
        t = tau0 + s * p * k
        vals.append(reg(name, t, p, N))
    # Mahler 係数
    c = []; row = list(vals)
    for j in range(K):
        c.append(row[0]); row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    vc = [int(pari.valuation(x, p)) if x != 0 else 10**6 for x in c]
    # 冪基底：G(k) = sum c_j binom(k, j)
    X = pari('x')
    G = pari(0)
    for j in range(K):
        if c[j] != 0: G += c[j] * pari.binomial(X, j)
    return vals, c, vc, G

def strassmann(G, p):
    co = [G.polcoef(n) for n in range(int(G.poldegree()) + 1)]
    vs = [int(pari.valuation(x, p)) if x != 0 else 10**6 for x in co]
    m = min(vs); Nst = max(i for i, v in enumerate(vs) if v == m)
    return vs, m, Nst

def zp_roots(G, p, prec):
    # 係数を有理数に持ち上げて p 進根を求め、Z_p のものだけ残す
    co = [pari.lift(G.polcoef(n)) if G.polcoef(n) != 0 else 0 for n in range(int(G.poldegree()) + 1)]
    co = [pari.truncate(x) if x != 0 else 0 for x in [G.polcoef(n) for n in range(int(G.poldegree()) + 1)]]
    Gq = sum(pari(co[n]) * pari('x') ** n for n in range(len(co)))
    rts = pari.polrootspadic(Gq, p, prec)
    return [r for r in rts if pari.valuation(r, p) >= 0], Gq

if __name__ == '__main__':
    name = sys.argv[1]
    out = open(f'out/zeros_{name}.jsonl', 'a')
    done = set()
    try:
        for L in open(f'out/zeros_{name}.jsonl'):
            d = json.loads(L); done.add((d['p'], d['r']))
    except FileNotFoundError: pass
    for p in PRIMES:
        for r in range(p):
            if (p, r) in done: continue
            st = disc_setup(name, p, r)
            rec = {'fam': name, 'p': p, 'r': r, 'K': K, 'N': N}
            if st is None: rec['type'] = 'aux-excluded'
            else:
                typ, tau0, s = st; rec.update(type=typ, tau0=tau0, step=s * p)
                if typ == 'ord':
                    t0 = time.time()
                    vals, c, vc, G = run_disc(name, p, tau0, s)
                    rec['v_samples_min'] = min(int(pari.valuation(x, p)) if x != 0 else 999 for x in vals)
                    rec['v_mahler'] = vc[:K]
                    tail = min(vc[K - 10:])
                    rec['tail'] = tail
                    vs, m, Nst = strassmann(G, p)
                    rec['strassmann'] = Nst; rec['minv'] = m
                    rts, Gq = zp_roots(G, p, tail)
                    R = []
                    for rt in rts:
                        dG = pari.subst(pari.deriv(Gq), 'x', rt)
                        vd = int(pari.valuation(dG, p)) if dG != 0 else 999
                        good = tail - vd           # k* の信頼できる桁（単根の Hensel 評価）
                        kk = int(pari.truncate(rt)) % p**max(good, 1)
                        # 直接の検算：k* を p^11 で切った整数ファイバーで正準な正則化子を計算
                        k11 = kk % p**CHK
                        vchk = int(pari.valuation(reg(name, tau0 + s * p * k11, p, 60), p))
                        R.append({'k': str(kk), 'v_dG': vd, 'reliable_k_digits': good,
                                  'tau_mod': f'{tau0}+{s*p}*k', 'check_v_at_k_mod_p11': vchk})
                    rec['roots'] = R; rec['secs'] = round(time.time() - t0, 1)
            out.write(json.dumps(rec) + '\n'); out.flush()
            print(name, p, r, rec.get('type'), rec.get('strassmann'), rec.get('tail'), [(x['reliable_k_digits'], x['check_v_at_k_mod_p11']) for x in rec.get('roots', [])], flush=True)
