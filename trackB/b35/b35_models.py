"""B-35: linear-algebra models for the C(C) carrier of Sch^Sha (log/B.md B461).

Mapping-torus picture: fibre cohomology W = H^1(Cbar, j_*V) with the Poincare form B
(nondegenerate, symmetric for elliptic curves), monodromy gamma = exp(N) preserving B.
Arithmetic Selmer (tensor Q) = ker N; the derived (Bockstein) pairing along the circle
direction is B restricted to ker N (invariants -> coinvariants -> dual), cf. Ulmer
1101.1939 Lecture 2 Prop 9.4.  Checks:
 (A) product case gamma = 1: derived pairing = B, nondegenerate (Kunneth carrier).
 (B) type III model: Eichler transvection on U + <2> (signature (2,1)): N^2 != 0,
     ker N = <e> isotropic -> derived pairing identically 0 on the Sha direction.
 (C) Kummer twist model: H^1(E1) x H^1(E2) with B = J x J (signature (2,2), the
     transcendental lattice U(2)+U(2) of Km(E1 x E2)), monodromy 1 x (Tate-curve unipotent):
     ker N 2-dim, B|ker N = 0.
 (D) lemma check on all models: B|ker N nondegenerate <=> N = 0; ker N -> W/NW iso <=> N = 0.
 (E) definite B (positive definite): a B-skew nilpotent integer N must be 0 (exhaustive
     search over small entries in dim 3).
"""
import itertools
from sympy import Matrix, eye, zeros, diag

def info(name, G, gamma):
    n = G.shape[0]
    N = gamma - eye(n)
    assert gamma.T * G * gamma == G, "gamma does not preserve B"
    # nilpotency order
    k = 0; P = eye(n)
    while P != zeros(n, n):
        P = P * N; k += 1
        assert k <= n
    ker = N.nullspace()
    K = Matrix.hstack(*ker) if ker else zeros(n, 0)
    restr = K.T * G * K
    # invariants -> coinvariants: rank of K in W/NW
    imN = N.columnspace()
    span = Matrix.hstack(*(imN + [K[:, i] for i in range(K.shape[1])])) if (imN or ker) else zeros(n, 0)
    rk_inv_to_coinv = span.rank() - (Matrix.hstack(*imN).rank() if imN else 0)
    ev = G.eigenvals()
    sig = (sum(m for v, m in ev.items() if v > 0), sum(m for v, m in ev.items() if v < 0))
    print(f"[{name}] dim={n} signature={sig} det(B)={G.det()} nilpotency order of N={k}")
    print(f"   dim ker N={K.shape[1]}  B|kerN={restr.tolist()}  rank(B|kerN)={restr.rank()}")
    print(f"   rank(ker N -> W/NW)={rk_inv_to_coinv}  N==0: {N == zeros(n, n)}  "
          f"derived pairing nondegenerate: {restr.rank() == K.shape[1]}")
    # lemma: nondegenerate <=> N = 0
    assert (restr.rank() == K.shape[1]) == (N == zeros(n, n))
    assert (rk_inv_to_coinv == K.shape[1]) == (N == zeros(n, n))
    return restr

# (A) product case
U = Matrix([[0, 1], [1, 0]])
G_A = diag(U, Matrix([[2]]))
info("A product gamma=1", G_A, eye(3))

# (B) Eichler transvection E_{e,v}(x) = x + (x.e) v - (x.v) e - (v.v)/2 (x.e) e
e = Matrix([1, 0, 0]); v = Matrix([0, 0, 1])
G = G_A
def dot(a, b): return (a.T * G * b)[0]
assert dot(e, e) == 0 and dot(e, v) == 0 and dot(v, v) == 2
gamma_B = eye(3) + v * (e.T * G) - e * (v.T * G) - (dot(v, v) / 2) * e * (e.T * G)
print("   gamma_B =", gamma_B.tolist())
info("B type III, U+<2>", G, gamma_B)

# (C) Kummer twist: J x J, monodromy 1 x [[1,1],[0,1]]
J = Matrix([[0, 1], [-1, 0]])
def kron(A, B):
    return Matrix(A.shape[0] * B.shape[0], A.shape[1] * B.shape[1],
                  lambda i, j: A[i // B.shape[0], j // B.shape[1]] * B[i % B.shape[0], j % B.shape[1]])
G_C = kron(J, J)
assert G_C == G_C.T
gamma_C = kron(eye(2), Matrix([[1, 1], [0, 1]]))
info("C Kummer twist J(x)J, 1(x)Tate", G_C, gamma_C)

# (E) definite: exhaustive search for B-skew nilpotent N != 0 with B = identity (dim 3, entries in -2..2)
found = 0
rng = range(-2, 3)
for entries in itertools.product(rng, repeat=3):
    a, b, c = entries
    N = Matrix([[0, a, b], [-a, 0, c], [-b, -c, 0]])  # B-skew for B = I
    if N != zeros(3, 3) and N**3 == zeros(3, 3):
        found += 1
print(f"[E definite B=I] nonzero skew nilpotent N with entries in [-2,2]: {found}")
# also B = diag(1,2,3) (still definite): N skew for B means B N antisymmetric
Bd = diag(1, 2, 3); found2 = 0
for entries in itertools.product(range(-2, 3), repeat=3):
    a, b, c = entries
    A = Matrix([[0, a, b], [-a, 0, c], [-b, -c, 0]])
    N = Bd.inv() * A
    if N != zeros(3, 3) and N**3 == zeros(3, 3):
        found2 += 1
print(f"[E definite B=diag(1,2,3)] nonzero skew nilpotent N: {found2}")
print("done")
