import json, itertools, numpy as np, time
from a2search2 import fano_configs, build_complex
from cx import build, h1_dim, snf_diag, rank_mod
res = []
for mods in [(3,2,2,2),(6,2,2)]:
    Ls = fano_configs(mods, limit=200)
    for ci,L in enumerate(Ls):
        X0 = build_complex(mods, L)
        if not X0: continue
        X = build(X0['nv'], X0['tris'])
        # connectivity
        nv = X['nv']; par = list(range(nv))
        def f(a):
            while par[a]!=a: par[a]=par[par[a]]; a=par[a]
            return a
        for a,b in X['E']: par[f(a)] = f(b)
        comps = len({f(a) for a in range(nv)})
        t=time.time()
        D2 = snf_diag(X['d1'].T)           # boundary C2->C1
        D1 = snf_diag(X['d0'].T)           # boundary C1->C0
        nE = len(X['E']); nT = len(X['T'])
        b1 = nE - len(D1) - len(D2); b2 = nT - len(D2)
        torsH1 = [d for d in D2 if d>1]
        dims = {p: h1_dim(X,p) for p in (2,3,5,7,11,13)}
        # H^2(F_p) dims
        h2 = {p: nT - rank_mod(X['d1'],p) for p in (2,3,5,7)}
        row = dict(mods=mods, config=ci, V=nv, E=nE, T=nT, components=comps, b1=b1, b2=b2,
                   torsion_H1Z=torsH1, H1_Fp=dims, H2_Fp=h2, euler=nv-nE+nT, sec=round(time.time()-t,1))
        print(json.dumps(row), flush=True); res.append(row)
