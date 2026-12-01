"""B-23: metric theta graph (2 vertices, 3 parallel edges of lengths a,b,c), b1 = 2.
f(s) = det(I - B e^{-sL}) with B the Hashimoto (non-backtracking) matrix on darts.
Compute det as a polynomial in x_i = e^{-s l_i}, then Taylor coefficients c_k(a,b,c)."""
import sympy as sp
a, b, c, s = sp.symbols('a b c s')
X = sp.symbols('x0:3')
L = [a, b, c]
darts = [(i, d) for i in range(3) for d in range(2)]
idx = {x: k for k, x in enumerate(darts)}
n = len(darts)
B = sp.zeros(n, n)
for (i, d) in darts:
    for (j, e) in darts:
        head = 1 if d == 0 else 0
        tail = 0 if e == 0 else 1
        if head == tail and j != i:
            B[idx[(i, d)], idx[(j, e)]] = 1
E = sp.diag(*[X[i] for (i, d) in darts])
P = sp.factor(sp.expand((sp.eye(n) - B * E).det(method='berkowitz')))
print("det in x:", P)
N = 6
sub = {X[i]: sum((-s*L[i])**k/sp.factorial(k) for k in range(N+1)) for i in range(3)}
poly = sp.Poly(sp.expand(sp.expand(P).subs(sub)), s)
coeffs = [sp.factor(poly.coeff_monomial(s**k)) for k in range(N)]
for k, ck in enumerate(coeffs):
    print(k, ck)
psi = a*b + b*c + c*a
c3 = sp.expand(coeffs[3])
print("c3 on psi=0 (c=-ab/(a+b)):", sp.factor(sp.together(c3.subs(c, -a*b/(a+b)))))
q, rem = sp.reduced(c3, [sp.expand(psi)], c, a, b)
print("c3 = q*psi + rem:  q =", sp.factor(q[0]), "  rem =", sp.factor(rem))
