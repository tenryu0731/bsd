import json, sys
from a2search2 import fano_configs, build_complex
groups = [(3,2,2,2),(6,2,2),(9,2,2,2),(3,4,2,2),(3,3,2,2,2),(15,2,2,2),(21,2,2,2),(3,2,2,2,2)]
for mods in groups:
    Ls = fano_configs(mods, limit=200)
    hit = None
    for L in Ls:
        X = build_complex(mods, L)
        if X: hit = (L, X); break
    print(json.dumps(dict(mods=mods, n_configs=len(Ls), found=bool(hit),
          nv=hit[1]['nv'] if hit else None, ntri=len(hit[1]['tris']) if hit else None,
          lines=[sorted(l) for l in hit[0]] if hit else None, T=hit[1]['T'] if hit else None)), flush=True)
