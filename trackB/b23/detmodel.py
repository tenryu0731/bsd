"""B-23: det(uI - A - tB), A = diag(0_r, D). (i) symmetric B: positive B00 => no jump; indefinite => accidental jump,
next coefficient needs D^{-1} (resolvent); (ii) skew B (A symmetric): G even in t => forced odd-k jumps (root-number type)."""
import sympy as sp
t, u = sp.symbols('t u')
r = 2; n = 4
d = sp.symbols('d1:3')
A = sp.diag(0, 0, *d)
Bs = sp.Matrix(n, n, lambda i, j: sp.Symbol('b%d%d' % (min(i, j), max(i, j))))
G = sp.expand((u*sp.eye(n) - A - t*Bs).det())
def jpat(G, K=4):
    out = []
    for k in range(K+1):
        ck = sp.Poly(G, t).coeff_monomial(t**k) if k else G.subs(t, 0)
        ck = sp.expand(ck)
        j = next((m for m in range(10) if sp.expand(sp.Poly(ck, u).coeff_monomial(u**m) if m else ck.subs(u, 0)) != 0), None)
        out.append(j)
    return out
B00 = Bs[:2, :2]
print("generic symmetric:", jpat(G))
G0 = sp.expand(G.subs(u, 0))
c2 = sp.Poly(G0, t).coeff_monomial(t**2); c3 = sp.Poly(G0, t).coeff_monomial(t**3)
print("t^2 coeff at u=0 / (det B00 * d1 d2):", sp.simplify(c2/(B00.det()*d[0]*d[1])))
# on det B00 = 0: b11 = b01^2/b00 ; null vector x = (b01, -b00)
sub = {sp.Symbol('b11'): sp.Symbol('b01')**2/sp.Symbol('b00')}
x = sp.Matrix([sp.Symbol('b01'), -sp.Symbol('b00')])
Bx = (Bs[2:, :2]*x).subs(sub)
derived = sp.Symbol('b00')**-1 * sum(Bx[i]**2/d[i] for i in range(2)) * d[0]*d[1]  # pdet(B00)=tr=b00+b11
lhs = sp.simplify(c3.subs(sub))
print("t^3 coeff on detB00=0:", sp.factor(lhs))
print("ratio to (x^T B D^-1 B x)*detD/b00 :", sp.simplify(lhs/derived))
# skew
Bk = sp.Matrix(n, n, lambda i, j: 0 if i == j else (sp.Symbol('k%d%d' % (i, j)) if i < j else -sp.Symbol('k%d%d' % (j, i))))
Gk = sp.expand((u*sp.eye(n) - A - t*Bk).det())
print("skew: G(t,u)-G(-t,u) =", sp.simplify(Gk - Gk.subs(t, -t)), " jpat:", jpat(Gk))
