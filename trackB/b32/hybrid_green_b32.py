"""B-32 (B431): hybrid Green function on E^an_Z over the Berkovich spectrum M(Z).

PREDICTIONS (recorded before running, 2026-12-01 19:55Z):
 (Q1) On the p-branch |.|_p^eps and the archimedean branch |.|_inf^eps the local Neron
      function scales exactly as eps*lambda_v (degree-1 homogeneous); limit at the trivial
      norm a_0 (eps -> 0) is 0 for every point.  95%.
 (Q2) The degree-0 (scale-invariant) data on each branch are the position of P on the
      skeleton circle (p split multiplicative: v(u)/v(q) mod 1, i.e. the component group)
      and the position on the torus E(C) (elliptic log / periods). Both are local and
      collapse at a_0 (fibre over a_0 is a tree).  95%.
 (Q3) Weights c_v giving a model-independent "integral over M(Z)" of the Green functions
      must satisfy c_p = c_inf for all p, i.e. only the global height survives.  99%.
 (Q4) Tate parameters: |q_p|_p^eps -> 1 and |q_inf|^eps -> 1 as eps -> 0, so the
      uniformisation locus of E does not reach a_0.  99%.
 (Q5) No nonzero t = -x/y of a rational point lies in the open unit disc at every
      non-archimedean place and at a_0 (product formula).  100% (elementary).
Curve: 4385a? [0,0,1,-7,0], N = 5*877, rank 2, generators (-2,2),(3,2) (A102), p = 5 split mult.
"""
import cypari2, math
pari = cypari2.Pari(); pari.set_real_precision(40)
E = pari('ellinit([0,0,1,-7,0])')
print("N, a_5, v5(disc):", pari.ellglobalred(E)[0], pari.ellap(E,5), pari.valuation(E.disc(),5))
gens = [pari('[-2,2]'), pari('[3,2]')]
pts = {'P':gens[0], 'Q':gens[1], 'P+Q':pari.elladd(E,gens[0],gens[1]), 'P-Q':pari.ellsub(E,gens[0],gens[1]),
       '2P':pari.ellmul(E,gens[0],2)}
p = 5; prec = 40
q = pari('ellinit([0,0,1,-7,0],O(5^%d)).tate[3]'%prec)
vq = int(pari.valuation(q,p)); logp = math.log(p)
print("Tate q_5: v_5(q) =", vq)
def B2(t): return t*t - t + 1/6.
def lam_tate(P):
    # Silverman, Advanced Topics VI.4.2 (normalisation with +(1/12) v(Delta) log p)
    u = pari.ellpointtoz(pari('ellinit([0,0,1,-7,0],O(5^%d))'%prec), P)
    vu = int(pari.valuation(u,p)); k = vu // vq; u = u / q**k; vu -= k*vq
    lam = -0.5*B2(vu/vq)*(-vq*logp)
    def nlog(z):  # -log|z|_p
        return int(pari.valuation(z,p))*logp
    if vu == 0: lam += nlog(1-u)
    for n in range(1,15):
        lam += nlog(1-q**n*u) + nlog(1-q**n/u)
    return lam, vu
def lam_formula(P):
    # Silverman, Math. Comp. 51 (1988) Thm 5.2 style, multiplicative case, without the (1/12)log|Delta| term
    x, y = P[0], P[1]; N = int(pari.valuation(E.disc(),p))
    a = int(pari.valuation(3*x**2 - 7, p)) if x != 0 else 99; b = int(pari.valuation(2*y+1,p))
    vx = int(pari.valuation(x,p)) if x != 0 else 99
    if min(a,b) <= 0 or vx < 0:
        return 0.5*max(0, -vx*logp)
    i = min(b, N/2.)
    return -(i*(N-i)/(2.*N))*logp
print("\n(Q1)/(Q2) p = 5 branch: lambda_5 two ways (difference should be (N/12)log5 = %.6f), skeleton position" % (int(pari.valuation(E.disc(),p))/12*logp))
for name,P in pts.items():
    lt, vu = lam_tate(P); lf = lam_formula(P)
    print(f"  {name:4s} lambda_Tate={lt:+.6f} lambda_formula={lf:+.6f} diff={lt-lf:+.6f}  v(u)/v(q)={vu}/{vq}  eps*lambda_Tate at eps=1,.1,.01,0: {[round(e*lt,6) for e in (1,.1,.01,0)]}")
print("\n(Q2) archimedean branch: position of P on E(C) in period coordinates (scale invariant)")
om = E.omega(); w1, w2 = complex(om[0]), complex(om[1])
for name,P in pts.items():
    z = complex(pari.ellpointtoz(E,P))
    # solve z = a w1 + b w2 with a,b real
    det = (w1.conjugate()*w2).imag
    b = (w1.conjugate()*z).imag/det; a = (z.conjugate()*w2).imag/det
    print(f"  {name:4s} (a,b) mod 1 = ({a%1:.6f}, {b%1:.6f})")
print("\n(Q3) model change x -> 5^2 x (u = 5): lambda_v shifts by log|u|_v; weighted sum invariant iff c_5 = c_inf")
for c5 in (1.0, 0.5, 2.0):
    shift = 1.0*math.log(5) + c5*(-math.log(5))   # c_inf*log|5|_inf + c_5*log|5|_5
    print(f"  c_inf=1, c_5={c5}: change of weighted height = {shift:+.6f}")
print("\n(Q4) |q|^eps as eps -> 0 (Tate parameter leaves every closed disc of radius < 1)")
tau = complex(om[1]/om[0]) if (complex(om[1]/om[0])).imag > 0 else complex(om[0]/om[1])
qinf = abs(complex(math.e)**(2j*math.pi*tau))
for e in (1, .1, .01, .001):
    print(f"  eps={e}: |q_inf|^eps={qinf**e:.6f}  |q_5|_5^eps={p**(-vq*e):.6f}")
print("\n(Q5) primes where t(mP) = -x/y is in the open unit disc (|t|_p < 1), m = 1..12, and |t|_inf")
P = gens[0]
for m in range(1,13):
    R = pari.ellmul(E,P,m); t = -R[0]/R[1]
    num = abs(int(pari.numerator(t))); den = abs(int(pari.denominator(t)))
    small = [int(f) for f in pari.factor(num)[0]] if num > 1 else []
    print(f"  m={m:2d}: primes with |t|_p<1: {small[:6]}{'...' if len(small)>6 else ''}; primes with |t|_p>1: {len(pari.factor(den)[0]) if den>1 else 0}; |t|_inf={float(abs(t)):.3e}; prod_v|t|_v=1 so never in all discs")
print("|t|_{a_0} = 1 for every t != 0, so the open unit disc over a_0 contains no nonzero rational point.")
