# B-49 (B601): Weil quadratic form of L(E,s) with derivative (jet) terms.
# Q^{(j)}(f) = QW(x^j f) = sum_gamma m_gamma |fhat^{(j)}(gamma)|^2 , computed from the prime side (explicit formula),
# basis e_n(x)=exp(i a n x)/sqrt(L) on [-L/2,L/2], a=2pi/L, |n|<=N.  Convention: f = sum c_n e_n, form = c^T Q conj(c).
# W(g) = A g(0) + 2 g(0)(CL+E1(L)) + 2 int_0^L (g(0)-g_s(x))/(e^x-1) dx - sum_{p^k<=lam^2} w(p^k) (g(log p^k)+g(-log p^k)),
# g = f * f~ (autocorrelation), g_s(x) = (g(x)+g(-x))/2, A = log(N_E/(4 pi^2)).  (Same functional as trackH/h32/ccm_lfun.py.)
import sys; sys.path.insert(0, '.')
sys.path.insert(0, '../h32')
from ccm_lfun import pari, mp, prime_weights
from math import comb, factorial

def poly_exp_int(coeffs, beta, lo, hi):
    """int_lo^hi (sum_k coeffs[k] y^k) e^{i beta y} dy"""
    if hi <= lo: return mp.mpc(0)
    if abs(beta) < mp.mpf(10)**(-30):
        return sum(c*(hi**(k+1)-lo**(k+1))/(k+1) for k, c in enumerate(coeffs))
    ib = mp.mpc(0, beta)
    def F(y):
        s = mp.mpc(0)
        for k, c in enumerate(coeffs):
            if c == 0: continue
            t = mp.mpc(0)
            for l in range(k+1):
                t += (-1)**l * mp.mpf(factorial(k))/factorial(k-l) * y**(k-l) / ib**(l+1)
            s += c*t
        return s*mp.exp(ib*y)
    return F(hi) - F(lo)

def make_g(m, n, j, L, a):
    """g_{mn}(u) = int phi_m(y) conj(phi_n(y-u)) dy with phi_n = y^j e_n."""
    def g(u):
        lo = max(-L/2, u-L/2); hi = min(L/2, u+L/2)
        # y^j (y-u)^j = sum_k coeff_k y^k
        co = [mp.mpf(0)]*(2*j+1)
        for i in range(j+1):
            co[j+i] += comb(j, i)*(-u)**(j-i)
        return mp.exp(mp.mpc(0, a*n*u))*poly_exp_int(co, a*(m-n), lo, hi)/L
    return g

def build_jet(E, lam2, Nmodes, j, deg=4):
    """Fast version: g_{mn}(u) = e^{i a n u} h_{m-n}(u); integral by fixed Gauss-Legendre nodes."""
    from mpmath.calculus.quadrature import GaussLegendre
    L = mp.log(lam2); a = 2*mp.pi/L
    NE = int(pari.ellglobalred(E)[0])
    A = mp.log(mp.mpf(NE)/(4*mp.pi**2))
    CL = mp.quad(lambda x: mp.exp(-x)/x - 1/mp.expm1(x), mp.linspace(0, L, 8))
    E1 = mp.e1(L)
    W = prime_weights(E, lam2)
    gl = GaussLegendre(mp.mp)
    K = 2*Nmodes + 6
    edges = mp.linspace(0, L, K+1)
    nodes = []
    for s0, s1 in zip(edges[:-1], edges[1:]):
        for x, w in gl.get_nodes(-1, 1, deg, mp.mp.prec):
            nodes.append(((s1-s0)/2*x + (s1+s0)/2, w*(s1-s0)/2))
    xs = [x for x, _ in nodes]; ws = [w for _, w in nodes]
    kern = [w/mp.expm1(x) for x, w in nodes]
    ls = [l for l, _ in W]; wl = [w for _, w in W]
    def h(delta, u):
        lo = max(-L/2, u-L/2); hi = min(L/2, u+L/2)
        co = [mp.mpf(0)]*(2*j+1)
        for i in range(j+1):
            co[j+i] += comb(j, i)*(-u)**(j-i)
        return poly_exp_int(co, a*delta, lo, hi)/L
    H = {}
    for dlt in range(-2*Nmodes, 2*Nmodes+1):
        H[dlt] = (h(dlt, mp.mpf(0)), [h(dlt, x) for x in xs], [h(dlt, -x) for x in xs], [h(dlt, l) for l in ls], [h(dlt, -l) for l in ls])
    ex = {n: ([mp.exp(mp.mpc(0, a*n*x)) for x in xs], [mp.exp(mp.mpc(0, a*n*l)) for l in ls]) for n in range(-Nmodes, Nmodes+1)}
    idx = list(range(-Nmodes, Nmodes+1)); M = len(idx)
    Q = mp.matrix(M, M)
    for i, m in enumerate(idx):
        for k, n in enumerate(idx):
            if k < i: continue
            h0, hp, hm, hlp, hlm = H[m-n]; exn, eln = ex[n]
            g0 = h0
            I = mp.fsum(kn*(g0 - (exn[q]*hp[q] + hm[q]/exn[q])/2) for q, kn in enumerate(kern))
            P = mp.fsum(wl[q]*(eln[q]*hlp[q] + hlm[q]/eln[q]) for q in range(len(ls)))
            v = A*g0 + 2*g0*(CL+E1) + 2*I - P
            Q[i, k] = v; Q[k, i] = mp.conj(v)
    return Q, idx, L, a

def ehat_jet(n, k, L, a):
    """d^k/dt^k ehat_n(t) at t=0, ehat_n(t)=int e^{i(t+an)x} dx/sqrt(L)"""
    co = [mp.mpf(0)]*k + [mp.mpc(0, 1)**k]
    return poly_exp_int(co, a*n, -L/2, L/2)/mp.sqrt(L)
