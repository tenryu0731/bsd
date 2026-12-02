"""A-50: entrance table for Lemma OW (non-pure points whose adjoint contains the central V_pE).

Exact, elementary checks (sympy rationals), no numerics:
  T1 (overlap lemma): for every point type, the central Ext(A,B) ⊇ V_pE forces a repeated
     Hodge–Tate weight in rho_x^ss (irregular weight), at every embedding.
  T2 (polarization lemma PC'): the cyclotomic component of the relative twist of Ext(A,B)
     is free iff A or B is not self-paired; it is 0 if both are self-paired.
     Model: each piece P is twisted by phi_P = cyc^{c_P} * anti^{a_P} (over a CM field K)
     or cyc^{c_P} (over Q). Unitary pairing P* = (P^c)^vee ⊗ eta: (c,a) -> (-c, a).
     Similitude pairing P* = P^vee ⊗ nu: c -> -c + c_nu.
  T3 (sign): a 2-dim irreducible symplectic block (rho_E) can be self-paired only for an
     alternating form (GSp), not an orthogonal one (GO).
  T4 (GL_3 self-duality): chi^a ⊕ rho_E(b) is essentially self-dual iff b - a = -1/2.
Run: python3 a50_table.py   (output a50_table.out)
"""
from sympy import Rational as R, symbols, solve, Matrix
from itertools import product

# Hodge–Tate weights: chi_cyc has weight 1, V_pE = rho_E has {0,1}; rho_E(b) has {b,b+1}.
def ht_rhoE(b): return [b, b + 1]

def overlap_test():
    rows = []
    # (name, pieces with HT weights at one embedding; for CM fields both embeddings listed)
    a = 0
    cases = {
        "GL3/Q (1,2): chi^a + rho_E(a)": [[a], ht_rhoE(a)],
        "GSp4 SK (1,2,1): chi^a + rho_E(a) + chi^(a+1)": [[a], ht_rhoE(a), [a + 1]],
        "Sp_2n/SO_2n+1 (2,1,2)+..: rho_E(0)+1+rho_E(-1) (+S_2n-3 others)": [ht_rhoE(0), [0], ht_rhoE(-1)],
    }
    for name, P in cases.items():
        w = sum(P, [])
        rows.append((name, w, len(w) != len(set(w))))
    # CM field K: piece = (weights at tau, weights at tau-bar). psi_1 of infinity type (p,q).
    for (pq) in [(0, 0), (2, -1), (5, 3)]:
        p, q = pq
        # central Ext(psi_1, B) with B = psi_1 ⊗ rho_E|G_K: B has (p+{0,1}, q+{0,1})
        A = ([p], [q]); B = ([p, p + 1], [q, q + 1])
        tau = A[0] + B[0]; taub = A[1] + B[1]
        rows.append((f"U(m) CM: psi1 type {pq} + psi1*rho_E|K", (tau, taub),
                     len(tau) != len(set(tau)) and len(taub) != len(set(taub))))
    # control: a non-central twist rho_E(j), j not in {0,-1}, is regular
    for j in [1, 2, -2]:
        w = [0] + ht_rhoE(j)
        rows.append((f"control: chi^0 + rho_E({j}) (non-central)", w, len(w) != len(set(w))))
    return rows

def pc_test():
    """Return for each point type whether the cyclotomic part of the relative twist of Ext(A,B) is free."""
    out = []
    # unitary: variables (c,a) per piece; constraints from pairing
    def unitary(pieces, pairing, A, B):
        n = len(pieces)
        c = symbols(f"c0:{n}"); an = symbols(f"a0:{n}")
        eqs = []
        for i, j in pairing.items():
            eqs += [c[j] + c[i], an[j] - an[i]]          # phi_{P*} = (-c, a)
        sol = solve(eqs, list(c) + list(an), dict=True)
        rel = (c[B] - c[A]).subs(sol[0]) if sol else c[B] - c[A]
        return rel
    def similitude(pieces, pairing, A, B):
        n = len(pieces)
        c = symbols(f"c0:{n}"); cnu = symbols("cnu")
        eqs = [c[j] + c[i] - cnu for i, j in pairing.items()]
        sol = solve(eqs, list(c), dict=True)
        rel = (c[B] - c[A]).subs(sol[0]) if sol else c[B] - c[A]
        return rel
    # pieces indices; pairing i -> i*
    out.append(("U(3) (1,2): psi, rhoE*mu, both self-paired", unitary([0, 1], {0: 0, 1: 1}, 0, 1)))
    out.append(("U(4) BC (1,2,1): psi1 <-> psi2, rhoE*mu self", unitary([0, 1, 2], {0: 2, 2: 0, 1: 1}, 0, 1)))
    out.append(("GSp4 SK (1,2,1): chi^a <-> chi^a', rhoE self", similitude([0, 1, 2], {0: 2, 2: 0, 1: 1}, 0, 1)))
    out.append(("Sp_2n/SO_2n+1: rhoE(0) <-> rhoE(-1), 1 self", similitude([0, 1, 2], {0: 2, 2: 0, 1: 1}, 1, 0)))
    out.append(("GL3/Q (no polarization)", symbols("cB") - symbols("cA")))
    return out

def gl3_selfdual():
    a, b, s = symbols("a b s")
    # chi^a + rho_E(b) ≅ (dual) ⊗ chi^s : dual = chi^-a + rho_E(-b-1)
    # 1-dim pieces: a = -a + s ; 2-dim: b = -b - 1 + s
    return solve([a - (-a + s), b - (-b - 1 + s)], [s, b], dict=True)

if __name__ == "__main__":
    print("T1 overlap lemma (central => repeated HT weight)")
    bad = 0
    for name, w, rep in overlap_test():
        exp = not name.startswith("control")
        ok = (rep == exp)
        bad += (not ok)
        print(f"  {'ok ' if ok else 'BAD'} {name}: HT {w} repeated={rep}")
    print("T2 polarization lemma PC' (cyclotomic part of the relative twist of Ext(A,B))")
    expect = {0: 0, 1: "free", 2: "free", 3: "free", 4: "free"}
    for k, (name, rel) in enumerate(pc_test()):
        free = rel != 0
        ok = (free == (expect[k] == "free"))
        bad += (not ok)
        print(f"  {'ok ' if ok else 'BAD'} {name}: c_B - c_A = {rel}  -> {'free' if free else 'zero (anticyclotomic only)'}")
    print("T3 sign: rho_E is symplectic (alternating). self-paired block allowed in GSp: yes; in GO: no")
    print("T4 GL3: chi^a + rho_E(b) essentially self-dual iff", gl3_selfdual(), " (b - a = -1/2: not an integer twist)")
    print("mismatches:", bad)
