"""A-61: finite models for Kim 2203.12159v6 Thm 1.16 and fine vs full Selmer at X = gamma - 1.

Setting (localised at the height-one prime X of Lambda, after inverting p):
  M   = X_Sel = Sel(Q_inf, E[p^inf])^dual   (finite length over the DVR Lambda_(X))
  C   = coker(H^1_Iw(Q,T) -> H^1_{/f,Iw}(Q_p,T))  (cyclic: H^1_{/f,Iw}(Q_p,T) has Lambda-rank 1)
  M_0 = X_0 = Sel_0(Q_inf, E[p^inf])^dual = M / C   (Poitou-Tate: 0 -> C -> M -> M_0 -> 0)
A finite-length module over a DVR with residue field k is modelled by (V, N) with V a
k-vector space and N nilpotent (N = action of X).  Jordan block sizes of N = exponents
m_i in  M = (+)_i Lambda/X^{m_i}.  "Semisimple at X" = N = 0.
Exhaustive over GF(2) (dim <= 5) and GF(3) (dim <= 4): every nilpotent N in Jordan form
and every vector c.  Predictions are in log/A.md A640.
"""
import itertools

def rank_mod(rows, p):
    rows = [list(r) for r in rows]; rk = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for rest in partitions(n - k, k): yield [k] + rest

def jordan_N(part):
    n = sum(part); N = [[0]*n for _ in range(n)]; pos = 0
    for b in part:
        for i in range(b - 1): N[pos+i+1][pos+i] = 1   # N e_i = e_{i+1} inside a block
        pos += b
    return N

def apply(N, v, p): return tuple(sum(N[i][j]*v[j] for j in range(len(v))) % p for i in range(len(v)))

def span_dim(vecs, p, n): return rank_mod(vecs, p) if vecs else 0

def image_basis(N, p, n, power):
    vecs = []
    for j in range(n):
        e = tuple(1 if i == j else 0 for i in range(n))
        for _ in range(power): e = apply(N, e, p)
        vecs.append(e)
    return vecs

def blocks_from_ranks(rk):
    """rk[j] = rank N^j (rk[0] = dim). returns sorted block sizes."""
    n = len(rk) - 1; nb = [rk[j-1] - rk[j] for j in range(1, n+1)] + [0]
    sizes = []
    for k in range(1, n+1): sizes += [k] * (nb[k-1] - nb[k])
    return sorted(sizes, reverse=True)

def analyse(N, c, p):
    n = len(c)
    # C = Lambda-span of c
    C = [c]; v = c
    for _ in range(n): v = apply(N, v, p); C.append(v)
    dC = span_dim(C, p, n); k = dC                    # C ~ Lambda/X^k
    # ranks of N^j on V and on V/C
    rkM = [n]; rkQ = [n - dC]
    for j in range(1, n+1):
        Im = image_basis(N, p, n, j)
        rkM.append(span_dim(Im, p, n))
        rkQ.append(span_dim(Im + C, p, n) - dC)
    bM, bQ = blocks_from_ranks(rkM), blocks_from_ranks(rkQ)
    NV = image_basis(N, p, n, 1)
    c_notin_XM = span_dim(NV + [c], p, n) > span_dim(NV, p, n)
    return dict(bM=bM, bQ=bQ, k=k, c_out=c_notin_XM, lenM=n, lenQ=n - dC)

out = []
def rep(tag, ok, msg=''):
    out.append((tag, ok)); print(f"[{'ok' if ok else 'FAIL'}] {tag}: {msg}")

stats = dict(cases=0, T1=0, T2=0, T3=0, T4ex=0, T5ex=0, T7=0, T8=0)
example_T4 = example_T5 = None
for p, nmax in [(2, 5), (3, 4)]:
    for n in range(1, nmax + 1):
        for part in partitions(n):
            N = jordan_N(part)
            for c in itertools.product(range(p), repeat=n):
                if not any(c): continue
                a = analyse(N, c, p); stats['cases'] += 1
                ssM = all(b == 1 for b in a['bM']); ssQ = all(b == 1 for b in a['bQ'])
                # T1: M semisimple => quotient semisimple and k <= 1
                if ssM and not (ssQ and a['k'] <= 1): stats['T1'] += 1
                # T2: quotient semisimple => at most one block of size >= 2 in M
                if ssQ and sum(1 for b in a['bM'] if b >= 2) > 1: stats['T2'] += 1
                # T3: quotient ss, k = 1, c not in XM => M semisimple
                if ssQ and a['k'] == 1 and a['c_out'] and not ssM: stats['T3'] += 1
                # T4: existence: quotient ss, c not in XM, M not ss
                if ssQ and a['c_out'] and not ssM:
                    stats['T4ex'] += 1
                    if example_T4 is None: example_T4 = (p, part, c, a)
                # T5: existence: quotient ss, k = 1, c in XM, M not ss (loc_p = 0 case)
                if ssQ and a['k'] == 1 and not a['c_out'] and not ssM:
                    stats['T5ex'] += 1
                    if example_T5 is None: example_T5 = (p, part, c, a)
                # T7: dim M/XM - dim M0/XM0 = 1 iff c not in XM, else 0
                d = len(a['bM']) - len(a['bQ'])
                if d != (1 if a['c_out'] else 0): stats['T7'] += 1
                # T8: given quotient ss and c not in XM: M ss <=> k = 1 <=> len(M) = #blocks(M)
                if ssQ and a['c_out']:
                    e1 = ssM; e2 = (a['k'] == 1); e3 = (a['lenM'] == len(a['bM']))
                    if not (e1 == e2 == e3): stats['T8'] += 1

rep('T1 Sch^Sel => Sch_0 and k<=1', stats['T1'] == 0, f"{stats['cases']} cases, violations {stats['T1']}")
rep('T2 Sch_0 => at most one non-trivial Jordan block in X_Sel', stats['T2'] == 0, f"violations {stats['T2']}")
rep('T3 Sch_0 & k=1 & loc_p!=0 => Sch^Sel', stats['T3'] == 0, f"violations {stats['T3']}")
rep('T4 Sch_0 & loc_p!=0 does NOT give Sch^Sel (counter-models exist)', stats['T4ex'] > 0,
    f"{stats['T4ex']} counter-models; first: p={example_T4[0]} X_Sel blocks {example_T4[3]['bM']} c={example_T4[2]} k={example_T4[3]['k']} X_0 blocks {example_T4[3]['bQ']}")
rep('T5 condition loc_p!=0 is needed in T3', stats['T5ex'] > 0,
    f"{stats['T5ex']} models; first: X_Sel blocks {example_T5[3]['bM']} c={example_T5[2]} X_0 blocks {example_T5[3]['bQ']}")
rep('T7 cork Sel - cork Sel_0 = [loc_p != 0]', stats['T7'] == 0, f"violations {stats['T7']}")
rep('T8 under Sch_0 & loc_p!=0: Sch^Sel <=> k=1 <=> length = #blocks', stats['T8'] == 0, f"violations {stats['T8']}")

# T6: Kim's mechanism (length identity) on X_0 = (+) Lambda/X^{m_i}:
# cork Sel_0(Q) = #i (each summand contributes Z_p-corank 1 to the X-coinvariants),
# ord_X char = sum m_i.  Equality <=> all m_i = 1.
bad = 0; tot = 0
for n in range(1, 9):
    for part in partitions(n):
        tot += 1
        if (len(part) == sum(part)) != all(m == 1 for m in part): bad += 1
rep('T6 length identity #blocks = sum m_i <=> all m_i = 1', bad == 0, f"{tot} partitions")

# T9: r = 1 world. cork Sel(Q) = 1, loc_p != 0 => cork Sel_0(Q) = 0, X_0 has no X-part,
# so Sch_0 is vacuous and Sch^Sel <=> k = 1 (single block of X_Sel at X has size k).
ok = True
for k in range(1, 7):
    N = jordan_N([k]); c = tuple(1 if i == 0 else 0 for i in range(k))
    a = analyse(N, c, 2)
    ok &= (a['bQ'] == [] and a['bM'] == [k] and a['c_out'] and ((k == 1) == all(b == 1 for b in a['bM'])))
rep('T9 r=1: Sch_0 vacuous, Sch^Sel <=> k=1 (= rank-one Schneider h_p(P,P)!=0)', ok, 'k=1..6')

print(f"\nsummary: {sum(1 for _, o in out if o)}/{len(out)} ok")
