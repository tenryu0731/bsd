"""A-43 段階 2：H-26 の芽 (V, N, Q, U) に Kato の z の像（局所の生成元 w と直線 ℓ）を載せる（厳密計算）。

模型（Λ_(T) = O を DVR、T は N で作用）：
  Poitou–Tate の列 0 → H¹_Iw = O·e → H¹_Iw(ℚ_p, F⁻) = O → X_∞ → X_fine → 0 で 1 ↦ w ∈ V（e ↦ T^a）。
  a = w の消滅の位数（N^a w = 0 ≠ N^{a−1} w）、λ = loc_p = Q(w, ·)|ker N（V/NV ≅ (ker N)^*）、
  z = T^s·(単数)·e、s = ord_T char X_fine = dim V − a（Kato の主予想＋IMC）、
  ℓ = e(0) の直線 = 巡回部分 O·w の底 N^{a−1} w（推論。Rubin 1994 の普遍ノルムの高さの式
  ⟨x, e(0)⟩ = c·λ(x)、c ≠ 0 ⇔ a = 1 と整合することを (R) で検査）。
  BKS の κ_∞（arXiv:1910.07404 §1.3.1：I^{r−1}/I^r の成分、r = rank E(ℚ)）は s ≤ r − 1 のときだけ非零。
事前予測（log/A.md A460・A461、実行前に記録）：
  (P1) Rubin 型の式 Q(ℓ, x) = c·λ(x)（x ∈ ker N）、c ≠ 0 ⇔ a = 1：外れ 0（100%）。
  (P2) λ = 0 ⇔ w ∈ im N：外れ 0（100%）。
  (P3) AS-13 のもとで ℓ ⊂ U ⇒ a = 1：外れ 0（100%）。
  (P4) r ≥ 1 の H-26 の全ての模型（¬Sch^Ш）で ℓ ⊂ U となる w が在る（w ∈ U を取る）：100%。
  (P5) ℓ ⊂ U の割合は Sch^Ш の成否と無関係（対照の Sch の模型でも同程度に起こり、どちらでも 0 でない）：90%。
  (P6) κ_∞^{BKS} ≠ 0（s ≤ r − 1）⇒ t = 0（O1_p）：外れ 0（100%、ord_T z ≥ dim Sel − 1 の言い直し）。
"""
import random
from sympy import Matrix, zeros

random.seed(43)
OUT = []
def say(*a):
    s = ' '.join(str(x) for x in a); OUT.append(s); print(s)

def germ(parts):
    """H-26 の germ と同じ：奇数長は自己双対、偶数長は対。"""
    parts = sorted(parts, reverse=True)
    chains, Qd, n, ev = [], {}, 0, {}
    for k in parts:
        if k % 2:
            idx = list(range(n, n + k)); n += k; chains.append(idx)
            for i in range(k): Qd[(idx[i], idx[k - 1 - i])] = (-1) ** i
        else:
            ev[k] = ev.get(k, 0) + 1
    for k, c in ev.items():
        assert c % 2 == 0
        for _ in range(c // 2):
            e = list(range(n, n + k)); f = list(range(n + k, n + 2 * k)); n += 2 * k
            chains += [e, f]
            for i in range(k):
                Qd[(e[i], f[k - 1 - i])] = (-1) ** i; Qd[(f[k - 1 - i], e[i])] = (-1) ** i
    N = zeros(n, n); Q = zeros(n, n)
    for c in chains:
        for i in range(len(c) - 1): N[c[i + 1], c[i]] = 1
    for (a, b), v in Qd.items(): Q[a, b] = v
    return N, Q, n

def rand_gl(n):
    while True:
        g = Matrix(n, n, lambda i, j: random.randint(-2, 2))
        if g.det() != 0: return g

def rk(vs): return Matrix.hstack(*vs).rank() if vs else 0

def intersect(A, B):
    if not A or not B: return []
    M = Matrix.hstack(*A, *[-b for b in B])
    res = []
    for s_ in M.nullspace():
        v = Matrix.hstack(*A) * s_[:len(A), :]
        if rk(res + [v]) > len(res): res.append(v)
    return res

def in_span(v, S): return rk(S + [v]) == rk(S)

def build(parts, r):
    """H-26 と同じ作り方で (N, Q, U, K, rad) を作る。"""
    N0, Q0, n = germ(parts)
    P = rand_gl(n); N = P.inv() * N0 * P; Q = P.T * Q0 * P
    K = N.nullspace(); I = N.columnspace(); rad = intersect(K, I)
    C = []
    for v in K:
        if rk(rad + C + [v]) > len(rad) + len(C): C.append(v)
    orth, pool = [], list(C)
    while len(orth) < r and pool:
        v = pool.pop(0)
        for w in orth: v = v - (w.T * Q * v)[0] / (w.T * Q * w)[0] * w
        if (v.T * Q * v)[0] != 0: orth.append(v)
        else:
            for w in list(pool):
                if (v.T * Q * w)[0] != 0: pool.remove(w); pool.insert(0, v + w); break
    U = [v + sum((random.randint(-3, 3) * x for x in rad), zeros(n, 1)) for v in orth]
    return N, Q, n, K, rad, U

def gram(A, B, Q): return Matrix([[(a.T * Q * b)[0] for b in B] for a in A])

def sch_sha(Q, K, U):
    """Sch^Ш：Q を ker N ∩ U^⊥ に制限して非退化（AS-13 のもとで）。"""
    if not U: W = K
    else:
        M = gram(U, K, Q)  # U × K
        W = [Matrix.hstack(*K) * s_ for s_ in M.nullspace()]
    if not W: return True, 0
    return gram(W, W, Q).det() != 0, len(W)

def analyse(parts, r, N, Q, n, K, U, w):
    g = sum(parts); m = len(parts); t = m - r
    if w.is_zero_matrix: return None
    a = 0; x = w
    while not x.is_zero_matrix: x = N * x; a += 1
    lam = [(w.T * Q * k)[0] for k in K]
    lam0 = all(v == 0 for v in lam)
    w_in_imN = in_span(w, N.columnspace())
    ell = (N ** (a - 1)) * w
    # (R) Q(ℓ, x) = c λ(x) for x in ker N
    vals = [(ell.T * Q * k)[0] for k in K]
    if lam0: c = None; rubin = all(v == 0 for v in vals)
    else:
        i0 = next(i for i, v in enumerate(lam) if v != 0); c = vals[i0] / lam[i0]
        rubin = all(vals[i] == c * lam[i] for i in range(len(K)))
    s = g - a
    return dict(a=a, s=s, lam0=lam0, w_in_imN=w_in_imN, rubin=rubin,
                c_nonzero=(c is not None and c != 0), ell_in_U=(in_span(ell, U) if U else False),
                bks_nonzero=(s <= r - 1), t=t)

def rand_vec(n): return Matrix(n, 1, lambda i, j: random.randint(-2, 2))

stats = dict(P1=[0, 0], P2=[0, 0], P3=[0, 0], P4=[0, 0], P6=[0, 0])
say('== 模型ごとの集計（w は乱数 40 本＋U の元 5 本＋rad を足した U の元 5 本）')
say('   型 r t | AS-13 Sch^Ш | #w  ℓ⊂U の数（うち a=1）  a の分布  κ∞^BKS≠0 の数')
sch_rates = {True: [], False: []}
models = [((3, 1), 1), ((3, 1, 1), 2), ((3, 1, 1), 1), ((2, 2, 1), 1), ((5, 1), 1),
          ((3, 3, 1, 1), 2), ((2, 2, 1, 1), 2), ((3, 1, 1, 1), 3),
          # 対照（Sch^Ш が成り立つ：Jordan 塊なし、t ≥ 1 あり・なし）
          ((1, 1), 1), ((1, 1, 1), 1), ((1, 1, 1), 2), ((1, 1, 1, 1), 2), ((1, 1), 2), ((1, 1, 1), 3)]
for parts, r in models:
    N, Q, n, K, rad, U = build(parts, r)
    GU = gram(U, U, Q)
    as13 = (GU.det() != 0) if U else True
    sch, _ = sch_sha(Q, K, U)
    ws = [rand_vec(n) for _ in range(40)]
    ws += [sum((random.randint(-2, 2) * u for u in U), zeros(n, 1)) for _ in range(5)] if U else []
    if U and rad:
        ws += [U[0] + sum((random.randint(-2, 2) * x for x in rad), zeros(n, 1)) for _ in range(5)]
    cnt, inU, inU_a1, adist, bks = 0, 0, 0, {}, 0
    found_P4 = False
    for w in ws:
        d = analyse(parts, r, N, Q, n, K, U, w)
        if d is None: continue
        cnt += 1; adist[d['a']] = adist.get(d['a'], 0) + 1
        # P1
        stats['P1'][0] += 1
        ok1 = d['rubin'] and ((d['c_nonzero'] == (d['a'] == 1)) or d['lam0'])
        stats['P1'][1] += (not ok1)
        # P2
        stats['P2'][0] += 1; stats['P2'][1] += (d['lam0'] != d['w_in_imN'])
        if d['ell_in_U']:
            inU += 1; inU_a1 += (d['a'] == 1)
            if as13:
                stats['P3'][0] += 1; stats['P3'][1] += (d['a'] != 1)
            if not sch: found_P4 = True
        if d['bks_nonzero']:
            bks += 1; stats['P6'][0] += 1; stats['P6'][1] += (d['t'] != 0)
    if (not sch) and r >= 1:
        stats['P4'][0] += 1; stats['P4'][1] += (not found_P4)
    rand_inU = None
    sch_rates[sch].append(inU)
    say(f'   {parts} {r} {len(parts)-r} | {as13} {sch} | {cnt} {inU}({inU_a1}) {dict(sorted(adist.items()))} {bks}')

say('== 予測の判定（試行数, 外れ）')
for k in ('P1', 'P2', 'P3', 'P4', 'P6'):
    say(f'   {k}: 試行 {stats[k][0]}, 外れ {stats[k][1]}')
say(f'   P5: ℓ⊂U の数  ¬Sch^Ш の模型 {sch_rates[False]}  Sch^Ш の模型 {sch_rates[True]}')

# 次元の試験：z の T 進展開が Selmer（T = 0）に落とす像の次元
say('== 次元の試験：H¹_Iw ⊗ O = O·e（自由階数 1）なので z = T^s u e、z/T^s mod T^m は O/T^m 上の生成元')
say('   → T = 0 の Selmer への像は直線 ℓ 1 本、整数の不変量は s だけ（u は e の取り方で消える）。')
say('   Sch^Ш が要るのは V_pШ（t 次元）上の Q の非退化。1 本の直線と 1 個の整数では t ≥ 1 の非退化を決めない。')
open(__file__.replace('.py', '.out'), 'w').write('\n'.join(OUT) + '\n')
