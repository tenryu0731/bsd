# B-21 stage 2: rank 2, m = l p^{n+1}.  MT pairing E(Q) x E_S(Q) -> I/I^2 with the l-part from the
# Mazur-Tate tame g-function (MT87 p.747; Portillo-Bobadilla arXiv 1709.01204 (18)):
#   <P,Q>_l = d(P'+P) d(P'+Q) / (d(P') d(P'+P+Q)) mod l   (Q reduces to O mod l), via EDS (eds.py).
# Prediction (R_S = det over E x E_S, basis x1 (loc_l != 0), w (loc_l = 0); E_S basis p x1, w):
#   R_S == x*a1 * (x*q(w) + y*H(w,w))  mod (p, I^3),  a1 = <x1, p x1>_l, q(w) = <w,w>_l
#   => [x^2]/[xy] = kappa * q(w)/H(w,w)  (kappa universal), [xy] = C * a1 * H(w,w) / delta^2.
import sys, os, re, json, cypari2
sys.set_int_max_str_digits(0)
from eds import Wn_mod
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)

def parse_job(lab, p):
    m = re.match(r'(\d+)([a-z]+)(\d+)', lab); N, iso, idx = m.groups()
    for line in open('jobsA.txt'):
        f = line.split()
        if f[1] == N and f[2] == iso+idx and int(f[6]) == p:
            return eval(f[3]), f[4], f[5]
    raise KeyError(lab)

def pt(s):
    X, Y, Z = [int(v) for v in s.strip('[]').split(':')]
    return pari(f'[{X}/{Z},{Y}/{Z}]')

def coords(P):
    x = pari.denominator(P[0]); d = int(pari.sqrtint(x))
    assert d*d == int(x)
    return int(P[0]*x), int(P[1]*d**3), d

def gval(ai, P, l, N, k=1):
    """<P, N P>_l with P' = kP: W_{k+1} W_{k+N} / (W_k W_{k+N+1})"""
    A, B, d = coords(P); A, B, d = A % l, B % l, d % l
    w = lambda n: Wn_mod(ai, A, B, d, l, n)
    num = w(k+1)*w(k+N) % l; den = w(k)*w(k+N+1) % l
    if num == 0 or den == 0: return None
    return num*pow(den, -1, l) % l

def run(fn):
    kind, lab, p = fn.split('.')[0], fn.split('.')[1], int(fn.split('.')[2])
    ai, s1, s2 = parse_job(lab, p)
    E = pari(f'ellinit({ai})')
    gr = pari.ellglobalred(E); T = int(gr[2])
    assert T % p != 0
    g = [pt(s1), pt(s2)]
    G = [pari.ellmul(E, gi, T) for gi in g]
    lines = open('outA/'+fn).read().splitlines()
    Ht = eval(lines[0][3:]); H = [pari(s) for s in Ht]
    def Hred(a, b):
        h = (a*a*H[0] + 2*a*b*H[1] + b*b*H[2]) * T*T
        if h == 0: return 0
        if pari.valuation(h, p) < 0: return None
        return int(pari.lift(pari.Mod(pari.truncate(h), p)))
    res = []
    for L in lines[2:]:
        f = L.split()
        l = int(f[0]); c = eval(L[L.index('coef')+5:L.index('xy%p')])
        x2, xy = c[3] % p, c[4] % p
        El = pari(f'ellinit({ai},{l})'); Nl = int(pari.ellcard(El))
        assert Nl % p == 0 and (Nl//p) % p != 0
        mm = Nl//p
        def red(P):
            A, B, d = coords(P)
            if d % l == 0: return pari('[0]')
            return pari(f'[Mod({A%l*pow(d*d%l,-1,l)%l},{l}), Mod({B%l*pow(pow(d,3,l),-1,l)%l},{l})]')
        u = [pari.ellmul(El, red(Gi), mm) for Gi in G]
        isO = lambda Q: len(Q) == 1
        if isO(u[0]) and isO(u[1]):
            res.append(dict(l=l, case='J', x2=x2, xy=xy)); continue
        if isO(u[1]): a, b, xv = 0, 1, (1, 0)
        else:
            k = next(k for k in range(p) if pari.ellmul(El, u[1], k) == u[0] or (k == 0 and isO(u[0])))
            a, b, xv = 1, (-k) % p, (0, 1)
        delta = (xv[0]*b - xv[1]*a) % p
        x1 = G[0] if xv == (1, 0) else G[1]
        w = pari.elladd(E, pari.ellmul(E, G[0], a), pari.ellmul(E, G[1], b))
        gl = int(pari.znprimroot(l))
        out = dict(l=l, case='S', x2=x2, xy=xy, delta=delta, ab=(a, b))
        for name, P, isw in (('x1', x1, False), ('w', w, True)):
            P0 = P; tries = 0
            cands = [(i, j) for i in range(3) for j in range(3)]
            while True:
                Pb = red(P)
                Np = 1 if isO(Pb) else int(pari.ellorder(El, Pb))
                if Np > 2: break
                tries += 1
                if tries >= len(cands): P = None; break
                i, j = cands[tries]   # q(w) mod p is invariant under w -> w + p z
                P = pari.elladd(E, P0, pari.ellmul(E, pari.elladd(E, pari.ellmul(E, G[0], i), pari.ellmul(E, G[1], j)), p))
            if P is None:
                out[name] = None; continue
            vals = []
            for kk in (1, 2):
                v = gval(ai, P, l, Np, kk)
                vals.append(None if v is None else int(pari.znlog(v, pari.Mod(gl, l))) % p)
            A_ = vals[0] if vals[0] is not None else vals[1]
            scale = Np if isw else Np//p
            assert scale % p != 0
            out[name] = dict(N=Np, dl=vals, q=A_*pow(scale, -1, p) % p, tries=tries)
        out['Hww'] = Hred(a, b)
        res.append(out)
    return dict(file=fn, ai=ai, p=p, T=T, res=res)

if __name__ == '__main__':
    fn = sys.argv[1]
    r = run(fn)
    os.makedirs('out', exist_ok=True)
    json.dump(r, open('out/'+fn.replace('.txt', '.json'), 'w'))
    print(json.dumps(r))
