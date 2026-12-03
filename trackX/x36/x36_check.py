"""X-36 check: dim_C Hom_{R[Q]}(W, rho) for real reps W of a finite group Q,
rho a complex irreducible rep viewed as a real rep.  Prediction (X431):
quaternionic rho (Q8 in SU(2))  -> every dim_C Hom is even (H^1 is an H-module);
real-type rho (S3, 2-dim)        -> odd values occur (dim_C Hom(sigma, rho) = 1);
complex-type rho (Z/3, omega)    -> odd values occur.
Also: split model N = M (x) W_rho, dim_C Hom_Q(N, rho) = 2 dim M for quaternionic rho."""
import numpy as np, itertools

def realify(A):
    """complex n x n -> real 2n x 2n, coordinates (Re, Im)."""
    return np.block([[A.real, -A.imag], [A.imag, A.real]])

def hom_dim_real(gensW, gensV):
    """dim_R of {X : X W(g) = V(g) X for all generators}."""
    m, n = gensW[0].shape[0], gensV[0].shape[0]
    rows = []
    for Wg, Vg in zip(gensW, gensV):
        # X (n x m): X Wg - Vg X = 0  ->  (Wg^T kron I_n - I_m kron Vg) vec(X) = 0
        rows.append(np.kron(Wg.T, np.eye(n)) - np.kron(np.eye(m), Vg))
    M = np.vstack(rows)
    return M.shape[1] - np.linalg.matrix_rank(M, tol=1e-9)

def dimC_hom(gensW, gens_rho):
    """dim_C Hom_{R[Q]}(W, rho_R): the space is a C-space via i acting on rho."""
    d = hom_dim_real(gensW, [realify(g) for g in gens_rho])
    assert d % 2 == 0
    return d // 2

i = 1j
# Q8 in SU(2): generators i, j  (quaternionic type)
Q8 = [np.array([[i, 0], [0, -i]]), np.array([[0, 1], [-1, 0]], dtype=complex)]
# S3 2-dim (real type), generators: rotation by 120deg, reflection
c, s = np.cos(2*np.pi/3), np.sin(2*np.pi/3)
S3 = [np.array([[c, -s], [s, c]], dtype=complex), np.array([[1, 0], [0, -1]], dtype=complex)]
# Z/3 with omega (complex type)
w = np.exp(2j*np.pi/3)
Z3 = [np.array([[w]])]

def real_irreps(gens):
    """the real irreducible constituent of rho_R (rho itself as real rep, or a real form)."""
    return [realify(g) for g in gens]

out = []
for name, G in [("Q8 (quaternionic)", Q8), ("S3 (real type)", S3), ("Z/3 omega (complex type)", Z3)]:
    rhoR = [realify(g) for g in G]
    e = hom_dim_real(rhoR, rhoR)
    out.append(f"{name}: dim_R End_RQ(rho_R) = {e}")
    for m in range(1, 4):
        W = [np.kron(np.eye(m), g) for g in rhoR]      # N = R^m (x) rho_R (split model)
        out.append(f"  m={m}: dim_C Hom_Q(R^m (x) rho_R, rho) = {dimC_hom(W, G)}")
    if name.startswith("S3"):
        sigma = [g.real for g in G]                     # real form of the real-type rep
        for m in range(1, 4):
            W = [np.kron(np.eye(m), g) for g in sigma]
            out.append(f"  m={m}: dim_C Hom_Q(R^m (x) sigma, rho) = {dimC_hom(W, G)}  (real form)")
    if name.startswith("Q8"):
        # twist by a positive real character |.|^t is invisible on a finite group; check the
        # antilinear J: J v = j conj(v), J^2 = -1, commutes with rho
        J = np.array([[0, 1], [-1, 0]], dtype=complex)
        ok = all(np.allclose(g @ J, J @ g.conj()) for g in G)
        out.append(f"  antilinear J (v -> J conj v) commutes with rho: {ok}; J conj(J) = {np.allclose(J @ J.conj(), -np.eye(2))} (= -1)")
print("\n".join(out))
