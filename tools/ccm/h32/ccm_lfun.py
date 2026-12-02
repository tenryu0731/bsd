# H-32 (H322): CCM-type finite truncation of the Weil quadratic form for L(E,s).
# Own implementation (CCM's code not used). Basis e_n(x)=exp(i a n x)/sqrt(L) on [-L/2,L/2], a=2pi/L, |n|<=N.
# Explicit formula (zeros 1+i*gamma):  sum_gamma ghat(gamma) = A g(0) + 2 int_0^inf [g(0)e^{-x}/x - g_s(x)/(e^x-1)] dx
#        - sum_n w(n) (g(log n)+g(-log n)),   A=log(N_E/(4pi^2)),  w(p^k)=(alpha^k+beta^k) log p / p^k.
import sys, cypari2, mpmath as mp
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
mp.mp.dps = 40

def prime_weights(E, X):
    """w(n) for prime powers n <= X, from Euler factors of L(E,s)."""
    out = []
    N = int(pari.ellglobalred(E)[0])
    for p in pari.primes(pari.primepi(X)):
        p = int(p); ap = int(pari.ellap(E, p))
        lp = mp.log(p)
        if N % p == 0:
            s = lambda k: mp.mpf(ap)**k
        else:
            seq = [mp.mpf(2), mp.mpf(ap)]
            def s(k, seq=seq, ap=ap, p=p):
                while len(seq) <= k: seq.append(ap*seq[-1] - p*seq[-2])
                return seq[k]
        k = 1; pk = p
        while pk <= X:
            out.append((mp.log(pk), s(k)*lp/mp.mpf(pk)))
            k += 1; pk *= p
    return out

def build(E, lam2, Nmodes):
    L = mp.log(lam2); a = 2*mp.pi/L
    NE = int(pari.ellglobalred(E)[0])
    A = mp.log(mp.mpf(NE)/(4*mp.pi**2))
    CL = mp.quad(lambda x: mp.exp(-x)/x - 1/mp.expm1(x), mp.linspace(0, L, 8))
    E1 = mp.e1(L)
    K = 2*Nmodes
    pts = lambda k: mp.linspace(0, L, max(8, 2*k+2))
    S = [mp.quad(lambda x: mp.sin(a*k*x)/mp.expm1(x), pts(k)) if k else mp.mpf(0) for k in range(K+1)]
    RP = [mp.quad(lambda x: (1-mp.cos(a*k*x))/mp.expm1(x), pts(k)) if k else mp.mpf(0) for k in range(K+1)]
    QX = [mp.quad(lambda x: x*mp.cos(a*k*x)/mp.expm1(x), pts(k)) for k in range(K+1)]
    Sk = lambda k: S[k] if k >= 0 else -S[-k]
    W = prime_weights(E, lam2)
    idx = list(range(-Nmodes, Nmodes+1)); M = len(idx)
    Q = mp.matrix(M, M)
    for i, m in enumerate(idx):
        for j, n in enumerate(idx):
            if j < i: continue
            if m == n:
                v = A + 2*CL + 2*E1 + 2*(RP[abs(n)] + QX[abs(n)]/L)
                v -= sum(w*2*(L-l)/L*mp.cos(a*n*l) for l, w in W)
            else:
                d = n - m; sg = -1 if d % 2 else 1
                v = -2*sg*(Sk(m)-Sk(n))/(a*d*L)
                v -= sum(w*2*sg*(mp.sin(a*m*l)-mp.sin(a*n*l))/(a*d*L) for l, w in W)
            Q[i, j] = v; Q[j, i] = v
    return Q, idx, L, a

def ehat(n, t, L, a):
    u = (t + a*n)
    if abs(u) < mp.mpf(10)**(-30): return mp.sqrt(L)
    return 2*mp.sin(u*L/2)/(u*mp.sqrt(L))

def sector(Q, idx, parity):
    """Restrict to even (parity=+1: e_n+e_-n) or odd (parity=-1: e_n-e_-n) combinations; orthonormal basis."""
    Nm = max(idx); pos = {n: i for i, n in enumerate(idx)}
    vecs = []
    if parity == 1: vecs.append({0: mp.mpf(1)})
    for n in range(1, Nm+1):
        vecs.append({n: 1/mp.sqrt(2), -n: parity/mp.sqrt(2)})
    k = len(vecs); R = mp.matrix(k, k)
    for i in range(k):
        for j in range(k):
            R[i, j] = sum(ci*cj*Q[pos[m], pos[n]] for m, ci in vecs[i].items() for n, cj in vecs[j].items())
    return R, vecs

def xi_hat_fn(vec, coeffs, L, a):
    def f(t):
        s = mp.mpf(0)
        for c, v in zip(coeffs, vec):
            for n, cn in v.items():
                s += c*cn*ehat(n, t, L, a)
        return s
    return f

def real_zeros(f, T, step):
    zs = []; t = mp.mpf(step)/7  # avoid t=0 exactly
    prev = f(t); x = t
    while x < T:
        y = x + step; fy = f(y)
        if prev*fy < 0:
            zs.append(mp.findroot(f, (x, y), solver='anderson'))
        x, prev = y, fy
    return zs
