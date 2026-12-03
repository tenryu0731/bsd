# X-33: inventory of discrete A-parameters built from Sym^a(rho_E) (x quadratic char) and Arthur SL2.
# Checks (1) weight-parity lemma: odd-weight constituents of Ad psi carry even-dim nu(e);
# (2) sign lemma: the global input of Arthur's eps_psi is exactly the root numbers of the
#     symplectic (odd c) constituents of Ad psi, i.e. the same constituents that carry
#     h^1(E)(k) (x Artin) when c=1; r enters only through e[1,chi] = (-1)^{ord}.
# Model assumptions (stated in review/X-33): non-CM E (Sym^a irreducible), blocks multiplicity-free,
# all blocks of one self-dual type (discrete); eps_psi(s_i)=prod over constituents of V_i(x)V_j
# (j != i) of the form Sym^c(x)chi (x) nu(e) with c odd: eps(1/2,Sym^c(x)chi)  [Arthur 2013 §1.5, memory].
import itertools, collections

def cg_gl2(a, b):  # Sym^a (x) Sym^b = sum_k Sym^{a+b-2k} (x) det^k
    return [a + b - 2*k for k in range(min(a, b) + 1)]
def cg_sl2(d, e):  # nu(d) (x) nu(e)
    return [d + e - 1 - 2*k for k in range(min(d, e))]

CH = ['1', 'eta']
def chmul(x, y): return '1' if x == y else 'eta'

def blocks_all(maxa=3, maxd=4):
    return [(a, d, x) for a in range(maxa+1) for d in range(1, maxd+1) for x in CH]

def typ(b):
    a, d, x = b
    return (-1)**a * (-1)**(d-1)   # +1 orthogonal, -1 symplectic (polarization sign rule)

def dim(b): return (b[0]+1)*b[1]

def analyse(psi):
    # cross constituents
    cons = collections.Counter()   # (c, chi, e) -> multiplicity in Ad
    eps = {}                        # i -> Counter of root-number labels (c,chi) with exponent
    for i, j in itertools.combinations(range(len(psi)), 2):
        (a, d, x), (b, f, y) = psi[i], psi[j]
        for c in cg_gl2(a, b):
            for e in cg_sl2(d, f):
                cons[(c, chmul(x, y), e)] += 1
    # self constituents: even c only (Sym^2/wedge^2 of Sym^a give even degrees)
    for a, d, x in psi:
        pass
    for i in range(len(psi)):
        cnt = collections.Counter()
        for j in range(len(psi)):
            if j == i: continue
            (a, d, x), (b, f, y) = psi[i], psi[j]
            for c in cg_gl2(a, b):
                for e in cg_sl2(d, f):
                    if c % 2 == 1:
                        cnt[(c, chmul(x, y))] += 1
        eps[i] = {k: v % 2 for k, v in cnt.items() if v % 2}
    return cons, eps

def main():
    B = blocks_all()
    n_psi = 0; viol_parity = 0; with_E = 0; E_in_eps = 0; E_drop = 0; tempered_E = 0
    examples = []
    for k in range(2, 4):
        for psi in itertools.combinations(B, k):
            if len({typ(b) for b in psi}) != 1: continue
            N = sum(dim(b) for b in psi)
            if N > 12: continue
            n_psi += 1
            cons, eps = analyse(psi)
            for (c, x, e), m in cons.items():
                if c % 2 == 1 and e % 2 == 1: viol_parity += 1
            Epieces = [(c, x, e) for (c, x, e) in cons if c == 1]
            if Epieces:
                with_E += 1
                if all(d == 1 for (_, d, _) in psi): tempered_E += 1
                bits = [eps[i].get((1, x), 0) for i in range(len(psi)) for x in CH]
                if any(bits): E_in_eps += 1
                else: E_drop += 1
                if len(examples) < 12:
                    examples.append((psi, sorted(Epieces), {i: eps[i] for i in eps}))
    print("discrete psi enumerated (N<=12, 2-3 blocks, a<=3, d<=4):", n_psi)
    print("parity-lemma violations (odd c with odd e):", viol_parity)
    print("psi whose Ad contains h^1(E)(x)chi pieces:", with_E, " of which tempered:", tempered_E)
    print("  ... where some eps(1/2,E(x)chi) enters eps_psi:", E_in_eps, " where it drops out (even exponent):", E_drop)
    print("examples (block=(a,d,chi): Sym^a rho_E (x) chi |x| nu(d)); E-pieces (c=1,chi,e); eps bits per s_i:")
    for ex in examples: print(" ", ex)

if __name__ == '__main__':
    main()
