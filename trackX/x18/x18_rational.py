# X-18 段階 2：零点 tau* の有理性の判定（格子簡約による最良近似、近似指数）と候補ファイバーの直接計算。
import cypari2, sys, json, math, signal
_argv = sys.argv; sys.argv = [sys.argv[0]]
from x18_zeros import *     # FAM, reg, pari（main は __name__ で守られている）
sys.argv = _argv
HMAX = 10**8

def shortest(alpha, p, M):
    """格子 {(a,b): a ≡ b*alpha (mod p^M)} の最短ベクトル（Gauss 簡約）。"""
    m = p**M
    u = (m, 0); v = (alpha % m, 1)
    def n2(w): return w[0]*w[0] + w[1]*w[1]
    if n2(u) < n2(v): u, v = v, u
    while True:
        # u を v で簡約
        mu = round((u[0]*v[0] + u[1]*v[1]) / n2(v)) if n2(v) else 0
        mu = (u[0]*v[0] + u[1]*v[1] + n2(v)//2) // n2(v)
        w = (u[0] - mu*v[0], u[1] - mu*v[1])
        if n2(w) >= n2(v): return v
        u, v = v, w

class TO(Exception): pass
def _alarm(s, f): raise TO()
signal.signal(signal.SIGALRM, _alarm)

def direct(name, a, b, p, secs=120):
    """有理ファイバー tau = a/b で、実の det と正準な p 進正則化子の付値を直接計算（時間制限つき）。"""
    t = pari(a) / b
    try:
        signal.alarm(secs)
        E = pari.ellinit(FAM[name][0](t) if b == 1 else [pari(x) for x in fam_rat(name, t)])
        if E[11] == 0: signal.alarm(0); return {'sing': True}
        Pt = [[pari(c) for c in Q] for Q in FAM[name][1](t)]
        ch = pari.ellglobalred(E)[1]
        Em = pari.ellchangecurve(E, ch); Pm = [pari.ellchangepoint(Q, ch) for Q in Pt]
        det = float(pari.matdet(pari.ellheightmatrix(Em, Pm)))
        res = {'det': det}
        if int(Em[11]) % p == 0 or pari.denominator(Em[11]) % p == 0: res['p'] = 'bad'
        elif int(pari.ellap(Em, p)) % p == 0: res['p'] = 'ss'
        else:
            R = pari.ellpadicregulator(Em, p, 40, Pm)
            res['vR'] = int(pari.valuation(R, p)) if R != 0 else 999
        signal.alarm(0); return res
    except TO:
        return {'timeout': secs}

def dep_over_K(name, pol):
    # 零点 tau* が既約多項式 pol の根なら、K = Q(tau*) 上で切断の実の高さ行列の det を計算（0 なら自明な零点）
    pol = pari(pol).substvar if False else pari(pol)
    pol = pari.subst(pol, 'x', pari('y'))
    K = pari.nfinit(pol); t = pari(f'Mod(y,{pol})')
    E = pari.ellinit([pari(c) for c in fam_rat(name, t)], K)
    Pt = [[pari(c) for c in Q] for Q in FAM[name][1](t)]
    return float(pari.matdet(pari.ellheightmatrix(E, Pt)))

def fam_rat(name, t):
    # F4 の a2 = (t^2+3t-6)/2 は有理数でも同じ式（// を / に）
    if name == 'F4':
        a2 = (t*t + 3*t - 6) / 2; return [1, a2, 1, -1 - a2, 0]
    return FAM[name][0](t)

if __name__ == '__main__':
    fams = sys.argv[1:] or ['F1', 'F2', 'F3', 'F4']
    out = open('out/rational_' + '_'.join(fams) + '.jsonl', 'w')
    for name in fams:
        try: recs = [json.loads(L) for L in open(f'out/zeros_{name}.jsonl')]
        except FileNotFoundError: continue
        for rec in recs:
            roots = rec.get('roots') or []
            if not roots: continue
            p = rec['p']; tau0 = rec['tau0']; step = rec['step']
            ks = [int(x['k']) for x in roots]
            for i, x in enumerate(roots):
                rel = x['reliable_k_digits']
                k = ks[i]
                # 近い根（重根の分裂）の距離
                dmin = min([int(pari.valuation(k - ks[j], p)) if k != ks[j] else 999 for j in range(len(ks)) if j != i] or [999])
                Mk = (min(rel, dmin) if dmin > 3 else rel) if rel > 0 else min(dmin, 40)
                M = min(Mk + 1, 61)        # tau* = tau0 + step*k の桁（step の p 進付値 1）
                tau = (tau0 + step * k) % p**M
                trivial = x['check_v_at_k_mod_p11'] >= 55
                row = {'fam': name, 'p': p, 'r': rec['r'], 'M': M, 'cluster_v': dmin, 'trivial_hint': trivial}
                tab = []
                for MM in range(10, M + 1, 10):
                    a, b = shortest(tau, p, MM); H = max(abs(a), abs(b))
                    tab.append((MM, H, round(MM * math.log(p) / math.log(H), 3) if H > 1 else None))
                row['mu_table'] = tab
                # 代数性：次数 d <= 4 の最小の整数関係（algdep）。一般の p 進数なら高さ ~ p^(M/(d+1))
                tp = pari(tau) + pari(f'O({p}^{M})')
                alg = []
                for d in (1, 2, 3, 4):
                    q = pari.algdep(tp, d); H = max(abs(int(c)) for c in pari.Vec(q))
                    gen = M * math.log(p) / (d + 1) / math.log(10)
                    alg.append((d, str(q) if H < 10**6 else None, round(math.log10(H), 1), round(gen, 1)))
                    if math.log10(H) < gen - 3:   # 有意に小さい：代数的な零点の候補
                        row['algebraic'] = str(q)
                        row['dep_over_K'] = dep_over_K(name, str(q)) if pari.poldegree(q) >= 2 else None
                        break
                row['algdep'] = alg
                # 高さ <= 1e8 の最良近似：p^M0 > 2*HMAX^2
                M0 = math.ceil(math.log(2 * HMAX**2) / math.log(p))
                if M >= M0:
                    a, b = shortest(tau, p, M0)
                    if b < 0: a, b = -a, -b
                    H = max(abs(a), abs(b)); row['best'] = (a, b, H)
                    if b != 0:
                        row['persist_v'] = int(pari.valuation((b * tau - a), p)) if (b * tau - a) % p**M else M
                    if H <= HMAX and b != 0 and math.gcd(a, b) == 1:
                        row['direct'] = direct(name, a, b, p, secs=90 if H > 10**4 else 300)
                out.write(json.dumps(row) + '\n'); out.flush()
                print(name, p, rec['r'], 'M', M, 'triv' if trivial else '', 'mu', [t[2] for t in tab], 'best', row.get('best'), 'persist', row.get('persist_v'), row.get('direct'), 'ALG', row.get('algebraic'), row.get('dep_over_K'), flush=True)
