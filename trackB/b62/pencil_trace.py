r"""B-62 (B731): specialization image of the rational elliptic surface <E, F> at the fiber E.

Image (x) Q of MW(S/Q(t)) at the fiber E = span of traces of Galois orbits of the
base locus E cap F (O is a flex, so the sum of all 9 base points is 0).
Test: random rational cubics F (no rational points of E used as input).
Predictions (log/B.md B731): N1 irreducible >= 90%, N2 linear factor in >= 80% of
reducible cases, N3 traces in the lattice of known generators (0 outliers),
N4 image rank 2 only with >= 2 linear factors, N5 total trace 0 (100%).
PARI 2.19.1 via cypari2, \p 120. Seeded RNG, deterministic.
"""
import random, cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
pari.set_real_precision(120)
G = lambda s: pari(s)

CURVES = {"389a1": "[0,1,1,-2,0]", "433a1": "[1,0,0,0,1]", "446d1": "[1,-1,0,-4,4]"}
NF, H = 300, 3
import sys
MODEL = sys.argv[1] if len(sys.argv) > 1 else "short"
MONO = [(i, j, 3 - i - j) for i in range(4) for j in range(4 - i)]  # x^i y^j z^k

def qrank(rows):
    from fractions import Fraction
    M = [[Fraction(a) for a in r] for r in rows]
    rk, col = 0, 0
    ncol = len(M[0]) if M else 0
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            col += 1; continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                fct = M[i][col] / M[rk][col]
                M[i] = [a - fct * b for a, b in zip(M[i], M[rk])]
        rk += 1; col += 1
    return rk

def run(name, ainv, seed):
    G(f"E0=ellinit({ainv}); c4=E0.c4; c6=E0.c6; A=-27*c4; B=-54*c6;")
    if MODEL == "short":
        G("E=ellinit([A,B]); f=x^3+A*x+B; tr(P)=P;")
    else:  # Y = 2y+a1x+a3 : Y^2 = 4x^3+b2x^2+2b4x+b6 (O still a flex); points mapped back to E0
        G("E=E0; f=4*x^3+E0.b2*x^2+2*E0.b4*x+E0.b6; tr(P)=[P[1],(P[2]-E0.a1*P[1]-E0.a3)/2];")
    r = G("R=ellrank(E); R[1]"); r2 = G("R[2]")
    gens = G("ellsaturation(E,R[4],100)")
    G(f"gg={gens}; zg=vector(#gg,i,ellpointtoz(E,gg[i])); om=E.omega;")
    ng = int(G("#gg"))
    tors = G("elltors(E)[1]")
    rnd = random.Random(seed)
    st = dict(n=0, irr=0, red=0, red_lin=0, degen=0, out=0, tot0=0, imrank=[0, 0, 0],
              rank2_lin2=0, rank2=0, parts={})
    for _ in range(NF):
        c = [rnd.randint(-H, H) for _ in MONO]
        if all(v == 0 for v in c):
            continue
        # reduce mod y^2=f: F(x,y,1) = A(x)+B(x)y  (y^2 -> f, y^3 -> y f)
        Aterms = {0: "1", 1: None, 2: "f", 3: None}
        A = "+".join(f"({c[m]})*x^{i}*{Aterms[j]}" for m, (i, j, k) in enumerate(MONO) if j in (0, 2)) or "0"
        B = "+".join(f"({c[m]})*x^{i}*{'1' if j == 1 else 'f'}" for m, (i, j, k) in enumerate(MONO) if j in (1, 3)) or "0"
        G(f"Ax={A}; Bx={B};")
        if G("Bx==0 || poldegree(gcd(Ax,Bx))>0") :
            st["degen"] += 1; continue
        G("Rx=Ax^2-Bx^2*f;")
        if G("Rx==0"):
            st["degen"] += 1; continue
        st["n"] += 1
        fac = G("factor(Rx)")
        nf = int(G("#factor(Rx)[,1]"))
        degs = sorted(int(G(f"poldegree(factor(Rx)[{i},1])")) * int(G(f"factor(Rx)[{i},2]")) for i in range(1, nf + 1))
        degs = [d for d in degs]
        key = "+".join(map(str, degs))
        st["parts"][key] = st["parts"].get(key, 0) + 1
        nonconst = [i for i in range(1, nf + 1) if int(G(f"poldegree(factor(Rx)[{i},1])")) > 0]
        if len(nonconst) == 1 and int(G(f"factor(Rx)[{nonconst[0]},2]")) == 1:
            st["irr"] += 1
        else:
            st["red"] += 1
            if any(int(G(f"poldegree(factor(Rx)[{i},1])")) == 1 for i in nonconst):
                st["red_lin"] += 1
        # traces of orbits
        G("zs=vector(0);")
        for i in nonconst:
            G(f"g=factor(Rx)[{i},1]; e=factor(Rx)[{i},2]; rts=polroots(g);"
              "t=sum(k=1,#rts,ellpointtoz(E,tr([rts[k],-subst(Ax,x,rts[k])/subst(Bx,x,rts[k])])));"
              "zs=concat(zs,[e*t]);")
        G("ztot=vecsum(zs); rel0=lindep(concat([ztot],om));")
        if abs(int(G("rel0[1]"))) == 1:
            st["tot0"] += 1
        # coordinates of each trace in the generator lattice
        vecs = []
        for i in range(1, int(G("#zs")) + 1):
            rel = G(f"lindep(concat(concat([zs[{i}]],zg),om))")
            lead = int(G("%s[1]" % rel))
            if lead == 0 or abs(int(G(f"vecmax(apply(abs,{rel}))"))) > 10**6:
                st["out"] += 1; continue
            if abs(lead) != 1:
                st["lead_not1"] = st.get("lead_not1", 0) + 1
            v = [int(G(f"{rel}[{j+2}]")) for j in range(ng)]
            vecs.append(v)
            if any(v):
                st.setdefault("examples", [])
                if len(st["examples"]) < 4:
                    st["examples"].append((degs, i, lead, v))
        rk = qrank(vecs)
        st["imrank"][rk] += 1
        if rk == 2:
            st["rank2"] += 1
            if sum(1 for i in nonconst if int(G(f"poldegree(factor(Rx)[{i},1])")) == 1) >= 2:
                st["rank2_lin2"] += 1
    return dict(name=name, mwrank=int(r), rank_ub=int(r2), ngens=ng, tors=int(tors), **st)

if __name__ == "__main__":
    print("MODEL", MODEL)
    for s, (nm, a) in enumerate(CURVES.items()):
        d = run(nm, a, 62000 + s)
        parts = sorted(d.pop("parts").items(), key=lambda kv: -kv[1])
        print(d)
        print("  partition types (degree x multiplicity):", parts[:12])
