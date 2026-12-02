# A-58 stage 2 (2): Dic3 = C3 x| C4 fields L = M . F with M the S3-closure of a cubic field with
# quadratic resolvent K = Q(sqrt D) and F a cyclic quartic field containing K. We want L unramified at 3.
import cypari2, itertools
gp = cypari2.Pari(); gp.allocatemem(2*10**9)
found = {}
R = 12
for a, b, c in itertools.product(range(-R, R+1), repeat=3):
    if c == 0: continue
    f = gp(f"x^3+{a}*x^2+{b}*x+{c}")
    if not gp.polisirreducible(f): continue
    d = int(gp.nfdisc(f))
    if d % 3 == 0: continue
    D = int(gp.coredisc(d))
    if D in (1,): continue  # cyclic cubic
    if D != 5: continue
    if d not in found:
        found[d] = str(gp.polredabs(f))
print("cubic fields with resolvent Q(sqrt5), 3 not | disc:", sorted(found.items(), key=lambda t: abs(t[0]))[:6])
# build L = splitting field of cubic, composed with Q(zeta5)
for d, pol in sorted(found.items(), key=lambda t: abs(t[0]))[:3]:
    gp(f"M = nfsplitting({pol}); Lp = polcompositum(M, polcyclo(5))")
    for i in range(1, int(gp("#Lp"))+1):
        gp(f"P = polredbest(Lp[{i}])")
        if int(gp("poldegree(P)")) != 12: continue
        gp("auts = nfgaloisconj(P)")
        n = int(gp("#auts"))
        # element orders in the Galois group
        gp("G = galoisinit(P)")
        orders = sorted(int(o) for o in gp("[permorder(g) | g <- galoiselements(G)]") ) if False else None
        gp("ords = vector(#G.group, k, permorder(G.group[k]))")
        ords = sorted(int(o) for o in gp("ords"))
        dL = gp("nfdisc(P)")
        print(f"cubic disc {d}: L = {gp('P')}  #Aut={n}  element orders={ords}  disc(L) factors={gp('factor(nfdisc(P))[,1]~')}  3 | disc(L)? {int(dL) % 3 == 0}  signature={gp('polsturm(P)')} real roots")
