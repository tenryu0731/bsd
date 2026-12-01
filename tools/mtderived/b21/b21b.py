# B-21 stage 3: rank 3 (B-16 data).  Predicted R_S terms from MT tame pairings (EDS) + p-adic heights.
import sys, os, json, itertools, cypari2
sys.set_int_max_str_digits(0)
from eds import Wn_mod
import b21a
from b21a import pari, pt, coords, gval

B16 = '/mnt/project-files/bsd-research/trackB/b16/'

def jobs():
    J = {}
    for line in open(B16+'jobsA.txt'):
        lab, ai, p, gs = line.strip().split('|'); J[(lab, int(p))] = (eval(ai), gs.split())
    return J

def solve_kernel(rows, p, n=3):
    """basis (list of int vectors mod p) of {v : row.v = 0 for row in rows}"""
    M = pari.matrix(len(rows), n, [x % p for r in rows for x in r]) if rows else None
    K = pari.matker(M * pari.Mod(1, p))
    return [[int(pari.lift(K[i, j])) for i in range(n)] for j in range(K.ncols())] if True else None

def run(fn):
    rec = json.loads(open(B16+'out/'+fn).read().strip().splitlines()[-1])
    lab, p = rec['lab'], rec['p']
    ai, gs = jobs()[(lab, p)]
    E = pari(f'ellinit({ai})'); T = int(pari.ellglobalred(E)[2]); assert T % p
    G = [pari.ellmul(E, pt(s), T) for s in gs]
    Hg = [[rec['H'][i][j] % p for j in range(3)] for i in range(3)]   # H~ on generators, mod p
    def Hf(u, v): return T*T*sum(u[i]*Hg[i][j]*v[j] for i in range(3) for j in range(3)) % p
    def comb(v):
        P = pari('[0]')
        for i in range(3):
            if v[i] % p: P = pari.elladd(E, P, pari.ellmul(E, G[i], v[i] % p))
        return P
    cache = {}
    def lamvec(l):
        if l in cache: return cache[l]
        El = pari(f'ellinit({ai},{l})'); Nl = int(pari.ellcard(El)); assert Nl % p == 0 and (Nl//p) % p
        def red(P):
            A, B, d = coords(P)
            if d % l == 0: return pari('[0]')
            return pari(f'[Mod({A%l*pow(d*d%l,-1,l)%l},{l}), Mod({B%l*pow(pow(d,3,l),-1,l)%l},{l})]')
        u = [pari.ellmul(El, red(Gi), Nl//p) for Gi in G]
        gen = next((x for x in u if len(x) > 1), None)
        lam = []
        for x in u:
            if len(x) == 1: lam.append(0); continue
            lam.append(next(k for k in range(1, p) if pari.ellmul(El, gen, k) == x))
        cache[l] = (El, Nl, red, lam); return cache[l]
    def qval(l, v, wtype):
        """<P, p P>_l (wtype False: p | ord) or <P,P>_l (wtype True), P = comb(v); -dlog convention applied later"""
        El, Nl, red, lam = lamvec(l)
        P0 = comb(v); P = P0
        cands = [(i, j, k) for i in range(2) for j in range(2) for k in range(2)]
        for t, (i, j, k) in enumerate(cands):
            if t: P = pari.elladd(E, P0, pari.ellmul(E, comb([i, j, k]), p))
            if wtype is False and t: return None   # do not perturb e-type points
            Pb = red(P); Np = 1 if len(Pb) == 1 else int(pari.ellorder(El, Pb))
            if Np > 2: break
        else: return None
        v1 = gval(ai, P, l, Np, 1)
        if v1 is None: v1 = gval(ai, P, l, Np, 2)
        if v1 is None: return None
        A = int(pari.znlog(v1, pari.Mod(int(pari.znprimroot(l)), l))) % p
        sc = Np//p if not wtype else Np
        assert sc % p
        return A*pow(sc, -1, p) % p
    def det3(m): return int(pari.matdet(pari.matrix(3, 3, [x for r in m for x in r]))) % p
    out = dict(lab=lab, p=p, T=T, single=[], pair=[])
    for ls in rec['L']:
        l = int(ls); El, Nl, red, lam = lamvec(l)
        c = rec['single'][str(l)]
        obs = {k: c[k] % p for k in ('300', '201', '102')}
        if all(x == 0 for x in lam):
            out['single'].append(dict(l=l, case='J', obs=obs)); continue
        j0 = next(i for i in range(3) if lam[i]); e = [int(i == j0) for i in range(3)]
        ws = []
        for i in range(3):
            if i == j0: continue
            k = lam[i]*pow(lam[j0], -1, p) % p
            v = [int(t == i) for t in range(3)]; v[j0] = (-k) % p; ws.append(v)
        delta = det3([e] + ws)
        a = qval(l, e, False)
        q1, q2 = qval(l, ws[0], True), qval(l, ws[1], True)
        q12s = qval(l, [(ws[0][t]+ws[1][t]) % p for t in range(3)], True)
        if None in (a, q1, q2, q12s):
            out['single'].append(dict(l=l, case='skip', obs=obs)); continue
        Q12 = (q12s - q1 - q2)*pow(2, -1, p) % p
        H11, H22, H12 = Hf(ws[0], ws[0]), Hf(ws[1], ws[1]), Hf(ws[0], ws[1])
        k = (Nl//p)*pow(delta*delta, -1, p) % p
        pred = {'300': (-k*a*(q1*q2 - Q12*Q12)) % p,
                '201': (k*a*(q1*H22 + q2*H11 - 2*Q12*H12)) % p,
                '102': (-k*a*(H11*H22 - H12*H12)) % p}
        out['single'].append(dict(l=l, case='S', obs=obs, pred=pred))
    keys3 = ['300', '210', '201', '120', '111', '102', '030', '021', '012', '003']
    for key, c in rec['pair'].items():
        l1, l2 = map(int, key.split(','))
        obs = {k: c[k] % p for k in keys3}
        L1, L2 = lamvec(l1)[3], lamvec(l2)[3]
        if all(x == 0 for x in L1) or all(x == 0 for x in L2):
            out['pair'].append(dict(l=key, case='J', obs=obs)); continue
        r = int(pari.matrank(pari.matrix(2, 3, L1 + L2)*pari.Mod(1, p)))
        if r < 2:
            out['pair'].append(dict(l=key, case='dep', obs=obs)); continue
        w = solve_kernel([L1, L2], p)[0]
        e1 = next(v for v in solve_kernel([L2], p) if sum(L1[i]*v[i] for i in range(3)) % p)
        e2 = next(v for v in solve_kernel([L1], p) if sum(L2[i]*v[i] for i in range(3)) % p)
        delta = det3([e1, e2, w])
        a1, a2 = qval(l1, e1, False), qval(l2, e2, False)
        d1, d2 = qval(l1, w, True), qval(l2, w, True)
        if None in (a1, a2, d1, d2):
            out['pair'].append(dict(l=key, case='skip', obs=obs)); continue
        hw = Hf(w, w)
        k = (lamvec(l1)[1]//p)*(lamvec(l2)[1]//p)*pow(delta*delta, -1, p) % p
        pred = {kk: 0 for kk in keys3}
        pred['210'] = (-k*a1*a2*d1) % p; pred['120'] = (-k*a1*a2*d2) % p; pred['111'] = (k*a1*a2*hw) % p
        out['pair'].append(dict(l=key, case='S', obs=obs, pred=pred))
    return out

if __name__ == '__main__':
    fn = sys.argv[1]
    r = run(fn)
    os.makedirs('out3', exist_ok=True)
    json.dump(r, open('out3/'+fn, 'w'))
    print(json.dumps(r)[:3000])
