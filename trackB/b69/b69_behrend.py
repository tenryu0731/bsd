"""B-69: Behrend sign vs refined dimension vs order in linear Lagrangian-intersection models.

Model: Frobenius-like isometry U of a (q-normalized) form G; the derived fixed locus
(graph of U ∩ diagonal) has tangent ker(U-1) (refined DT dimension), Behrend count
(-1)^{dim ker(U-1)}, and the "L side" is det(1 - tU) with ord_{t=1} = alg. multiplicity.
Claims tested (predictions recorded in log/B.md B801 before running):
 (E1) orthogonal type (G symmetric): (-1)^{dim ker} == (-1)^{alg mult} always.
 (E2) symplectic type (G alternating): there exist U with (-1)^{dim ker} != (-1)^{alg mult}.
 (E3) both types: dim ker == alg mult  <=>  U semisimple at eigenvalue 1.
 (E4) orthogonal type: alg mult - dim ker is even.
Exact arithmetic over QQ (sympy).
"""
import random, itertools, sympy as sp

random.seed(69)

def rand_int_mat(n, lo=-2, hi=2):
    return sp.Matrix(n, n, lambda i, j: random.randint(lo, hi))

def witt_form(n, kind):
    """hyperbolic form on Q^n: orthogonal (n any) or symplectic (n even)."""
    G = sp.zeros(n, n)
    m = n // 2
    for i in range(m):
        if kind == 'O':
            G[i, n-1-i] = G[n-1-i, i] = 1
        else:
            G[i, n-1-i] = 1; G[n-1-i, i] = -1
    if kind == 'O' and n % 2 == 1:
        G[m, m] = 1
    return G

def rand_lie_nilpotent(n, kind):
    # In the anti-diagonal Witt basis, strictly upper triangular X with X^T G + G X = 0 is nilpotent.
    G = witt_form(n, kind)
    A = sp.zeros(n, n)
    for i in range(n):
        for j in range(i+1, n):
            A[i, j] = random.randint(-1, 1) if random.random() < 0.5 else 0
    X = (A - G.inv() * A.T * G) / 2
    # X is strictly upper triangular? G^{-1} A^T G conjugates lower-tri to upper-tri in this basis.
    return G, X

def exp_nil(X):
    n = X.shape[0]
    U = sp.eye(n); P = sp.eye(n)
    for k in range(1, n+1):
        P = P * X / k
        if P == sp.zeros(n, n):
            break
        U = U + P
    return U

def rand_semisimple_isometry(G, kind, n):
    # product of random reflections/transvections fixing nothing special; use Cayley transform
    # of a random element of the Lie algebra: U = (1+Y)(1-Y)^{-1}
    while True:
        A = rand_int_mat(n)
        Y = (A - G.inv() * A.T * G) / 2
        if (sp.eye(n) - Y).det() != 0:
            return (sp.eye(n) + Y) * (sp.eye(n) - Y).inv()

def stats(U):
    n = U.shape[0]
    t = sp.symbols('t')
    P = sp.Poly(sp.expand((sp.eye(n) - t * U).det()), t)
    alg = 0
    while P.eval(1) == 0 and not P.is_zero:
        P = sp.Poly(sp.quo(P.as_expr(), t - 1, t), t); alg += 1
    dk = n - (U - sp.eye(n)).rank()
    semis = ((U - sp.eye(n))**alg).rank() == (U - sp.eye(n)).rank() if alg > 0 else True
    return alg, dk, semis

def run():
    out = []
    counts = {k: dict(n=0, E1=0, E2viol=0, E3=0, E4=0) for k in 'OS'}
    for kind in 'OS':
        for n in ([3, 4, 5, 6, 7] if kind == 'O' else [2, 4, 6]):
            for trial in range(40):
                G, X = rand_lie_nilpotent(n, kind)
                assert X.T * G + G * X == sp.zeros(n, n)
                Uu = exp_nil(X)
                # block-sum with a semisimple isometry of a second copy to mix eigenvalues
                m = random.choice([0, 2, 3]) if kind == 'O' else random.choice([0, 2])
                if m:
                    G2 = witt_form(m, kind); V = rand_semisimple_isometry(G2, kind, m)
                    U = sp.diag(Uu, V); GG = sp.diag(G, G2)
                else:
                    U, GG = Uu, G
                assert U.T * GG * U == GG
                alg, dk, ss = stats(U)
                c = counts[kind]; c['n'] += 1
                if (dk - alg) % 2 == 0: c['E1'] += 1
                else: c['E2viol'] += 1
                if (dk == alg) == ss: c['E3'] += 1
                if (alg - dk) % 2 == 0: c['E4'] += 1
                out.append((kind, n + m, alg, dk, ss))
    return counts, out

if __name__ == '__main__':
    counts, out = run()
    for k, c in counts.items():
        print(k, c)
    jt = {}
    for kind, N, alg, dk, ss in out:
        jt.setdefault(kind, set()).add((alg, dk))
    for k in jt: print(k, 'observed (alg,dimker):', sorted(jt[k]))
