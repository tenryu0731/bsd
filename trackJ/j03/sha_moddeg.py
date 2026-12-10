# J-03: for optimal curves (Cremona index 1 in each class; 990h3 exception noted) with
# analytic rank 0 or 2, compute Sha_an = L^(r)(E,1)/r! / ellbsd(E)/Reg and the modular degree.
# usage: python3 -I sha_moddeg.py NMIN NMAX OUT DATADIR
import sys, json, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
pari.default("datadir", sys.argv[4])
nmin, nmax, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
f = open(out, "a")
for N in range(nmin, nmax+1):
    try:
        rows = pari.ellsearch(N)
    except Exception:
        continue
    seen = set()
    for r in rows:
        name = str(r[0]); cls = name.rstrip("0123456789")
        if cls in seen: continue
        seen.add(cls)
        if cls == "990h": name = "990h3"
        E = pari.ellinit(pari.ellsearch(name)[0][1]) if cls=="990h" else pari.ellinit(r[1])
        rank_data = pari.ellanalyticrank(E)
        rk = int(rank_data[0]); Lr = rank_data[1]
        if rk not in (0, 2): continue
        bsd = pari.ellbsd(E)
        if rk == 0:
            sha = Lr / bsd
        else:
            gens = r[2]
            if len(gens) != 2: continue
            reg = pari.matdet(pari.ellheightmatrix(E, gens))
            sha = Lr / pari.factorial(2) / bsd / reg
        md = pari.ellmoddegree(E); md = int(md[0]) if pari.type(md)=="t_VEC" else int(md)
        tors = int(pari.elltors(E)[0])
        isog = [int(x) for x in pari.ellisomat(E)[1][0]] if True else []
        f.write(json.dumps({"N": N, "name": name, "rank": rk, "sha": float(sha), "moddeg": md,
                            "tors": tors, "isogdeg": isog}) + "\n")
    f.flush()
