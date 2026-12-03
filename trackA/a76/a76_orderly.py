# A-76 stage 2: T-adic valuation of theta_l mod p for orderly vs Kato primes l (l = 1 mod p).
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
pari('thv(M,xp,l,p)=my(g=znprimroot(l),v=vector(p),a=1);for(k=0,l-2,v[(k%p)+1]+=mseval(M,xp,[a/l,oo]);a=a*lift(g)%l);v')
CURVES = sys.argv[1].split(';')
P = int(sys.argv[2]); LMAX = int(sys.argv[3])
for lab in CURVES:
    E = pari(f'ellinit({lab})')
    r = int(pari.ellanalyticrank(E)[0])
    gr = pari.ellglobalred(E); tam = int(gr[2]); N = int(E[11] if False else pari.ellglobalred(E)[0])
    tors = int(pari.elltors(E)[0])
    iso = int(pari(f'#ellisomat(ellinit({lab}),{P})[1]')) if True else 0
    ms = pari.msfromell(E, 1); M, xp = ms[0], ms[1]
    rows = []; vals_content = 0
    l = 1
    while True:
        l = int(pari.nextprime(l+1))
        if l > LMAX: break
        if (l-1) % P or N % l == 0: continue
        El = pari(f'ellinit({lab},{l})'); card = int(pari.ellcard(El))
        kind = 'K' if card % P == 0 else 'O'
        v = pari("thv")(M, xp, l, P)
        v = [pari(x) for x in v]
        den = 1
        for x in v: den = int(pari.lcm(den, pari.denominator(x)))
        vi = [int(x*den) for x in v]
        c = [sum(int(pari.binomial(b, j))*vi[b] for b in range(P)) for j in range(P)]
        vden = 0
        while den % P == 0: den//=P; vden += 1
        # valuation of c_j in p; v_T mod p after removing denominators: first j with v_p(c_j) - vden == 0 ... report min
        vp = [ (999 if cj == 0 else int(pari.valuation(cj, P))) - vden for cj in c]
        vT = next((j for j in range(P) if vp[j] <= 0), None)
        rows.append((l, kind, card % (P*P) == 0, vT, min(vp)))
    from collections import Counter
    co = Counter((k, vT) for (_, k, _, vT, _) in rows)
    neg = [x for x in rows if x[4] < 0]
    print(lab, 'N', N, 'r', r, 'p', P, 'tam', tam, 'tors', tors, 'isoP', iso, 'n_l', len(rows), dict(sorted(co.items(), key=str)), 'negval', len(neg), flush=True)
    for x in rows:
        if x[1] == 'O' and (x[3] is not None and x[3] < 2*r): print('  ORDERLY_LOW', x)
