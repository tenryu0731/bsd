"""Abelian Cayley-type 2-complexes with Heawood (Fano incidence) vertex links = quotients of A2~ buildings (q=2)
by subgroups of type-rotating A2~ groups with abelian vertex-transitive quotient.
Group A given as Z/n1 x ... ; P = 7 elements, 7 zero-sum triples forming a Fano plane, orientations -> Heawood links."""
import itertools, sys, json
from collections import defaultdict

def elems(mods):
    return list(itertools.product(*[range(m) for m in mods]))
def add(a,b,mods): return tuple((x+y)%m for x,y,m in zip(a,b,mods))
def neg(a,mods): return tuple((-x)%m for x,m in zip(a,mods))

def fano_configs(mods, limit=50):
    A = elems(mods); zero = tuple(0 for _ in mods)
    nz = [a for a in A if a != zero and neg(a,mods) != a]
    idx = {a:i for i,a in enumerate(A)}
    out = []
    # zero-sum triples of distinct elements
    nzs = set(nz)
    trip = set()
    for a,b in itertools.combinations(nz,2):
        c = neg(add(a,b,mods),mods)
        if c in nzs and c != a and c != b: trip.add(frozenset((a,b,c)))
    trip = list(trip)
    by = defaultdict(list)
    for t in trip:
        for a in t: by[a].append(t)
    # backtrack: choose lines; points = union must be 7 with P cap -P empty, Fano
    def bt(lines, pts):
        if len(out) >= limit: return
        if len(lines) == 7:
            if len(pts) == 7: out.append(list(lines))
            return
        # next: pick a point with < 3 lines, or start
        cnt = defaultdict(int)
        for l in lines:
            for a in l: cnt[a] += 1
        cand_pt = [a for a in pts if cnt[a] < 3]
        if not cand_pt: return
        a = min(cand_pt, key=lambda x: (cnt[x], idx[x]))
        for t in by[a]:
            if t in lines: continue
            newpts = pts | t
            if len(newpts) > 7: continue
            if any(neg(x,mods) in newpts for x in newpts): continue
            if any(len(t & l) != 1 for l in lines): continue
            bt(lines + [t], newpts)
    start = trip
    seen = set()
    for t in start:
        if len(out) >= limit: break
        bt([t], set(t))
    # dedupe
    res = []
    for L in out:
        k = frozenset(L)
        if k not in seen: seen.add(k); res.append(L)
    return res

def build_complex(mods, lines):
    A = elems(mods)
    P = sorted(set().union(*lines))
    for orient in itertools.product((0,1), repeat=7):
        T = []
        for l,o in zip(lines, orient):
            a,b,c = sorted(l)
            cyc = (a,b,c) if o == 0 else (a,c,b)
            T += [cyc, cyc[1:]+cyc[:1], cyc[2:]+cyc[:2]]
        succ = defaultdict(set)
        for a,c,e in T: succ[a].add(c)
        # link: a ~ -c for c in succ[a]; girth 6 <=> no two points share two successors
        if any(len(succ[a] & succ[b]) > 1 for a,b in itertools.combinations(P,2)): continue
        # each line-vertex -c adjacent to 3 points
        pred = defaultdict(set)
        for a in P:
            for c in succ[a]: pred[c].add(a)
        if any(len(pred[c]) != 3 for c in P): continue
        idx = {a:i for i,a in enumerate(A)}
        tris = set()
        ok = True
        for g in A:
            for a,c,e in T:
                v = (g, add(g,a,mods), add(add(g,a,mods),c,mods))
                if len(set(v)) < 3: ok = False; break
                tris.add(tuple(sorted(idx[x] for x in v)))
            if not ok: break
        if not ok: continue
        # verify link of 0 is Heawood (14 vertices, 21 edges, bipartite cubic, girth 6)
        z = idx[tuple(0 for _ in mods)]
        adj = defaultdict(set)
        for t in tris:
            if z in t:
                u,v = [w for w in t if w != z]; adj[u].add(v); adj[v].add(u)
        if len(adj) != 14 or any(len(s) != 3 for s in adj.values()): continue
        if any(len(adj[u] & adj[v]) > 1 for u,v in itertools.combinations(adj,2)): continue
        return dict(nv=len(A), tris=sorted(tris), T=T, P=P, orient=orient)
    return None

if __name__ == '__main__':
    groups = [(n,) for n in range(15, 64)] + [(3,3,3),(3,9),(5,5),(7,7),(3,3,5),(4,4,3)]
    found = []
    for mods in groups:
        for L in fano_configs(mods, limit=20):
            X = build_complex(mods, L)
            if X:
                print(json.dumps(dict(mods=mods, nv=X['nv'], ntri=len(X['tris']), lines=[sorted(l) for l in L], T=X['T'])), flush=True)
                found.append(mods); break
