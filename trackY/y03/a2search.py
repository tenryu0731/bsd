"""Search abelian (cyclic) quotients of type-rotating A2~ groups: P subset Z/n, |P|=7, triples x+y+z=0 in P
   giving a polarity of the Fano plane; build complex and check vertex links = Heawood graph."""
import itertools, sys
from collections import defaultdict

def is_fano(lines):
    L = [frozenset(l) for l in lines]
    if len(set(L)) != 7 or any(len(l)!=3 for l in L): return False
    return all(len(a & b) == 1 for a,b in itertools.combinations(L,2))

def check_P(n, P):
    Pset = set(P)
    if 0 in Pset or any((-x) % n in Pset for x in P): return None
    lam = {}
    for x in P:
        ys = [y for y in P if (-x-y) % n in Pset]
        if len(ys) != 3: return None
        lam[x] = ys
    if not is_fano(list(lam.values())): return None
    T = [(x,y,(-x-y)%n) for x in P for y in lam[x]]
    tris = set()
    for g in range(n):
        for x,y,z in T:
            t = (g, (g+x)%n, (g+x+y)%n)
            if len(set(t)) < 3: return None
            tris.add(tuple(sorted(t)))
    # link of 0
    S = set(P) | {(-x)%n for x in P}
    if len(S) != 14: return None
    ledges = set()
    for t in tris:
        if 0 in t:
            a,b = [v for v in t if v != 0]; ledges.add((min(a,b),max(a,b)))
    if len(ledges) != 21: return None
    adj = defaultdict(set)
    for a,b in ledges: adj[a].add(b); adj[b].add(a)
    if set(adj) != S or any(len(adj[v])!=3 for v in S): return None
    # bipartite P vs -P and girth 6
    for a,b in ledges:
        if (a in Pset) == (b in Pset): return None
    # girth: no 4-cycles
    for a,b in itertools.combinations(S,2):
        if len(adj[a] & adj[b]) > 1: return None
    return sorted(tris)

found = []
for n in range(15, int(sys.argv[1]) if len(sys.argv)>1 else 120):
    units = [u for u in range(1,n) if __import__('math').gcd(u,n)==1]
    # multiplicative subgroups of order 7
    for m in units:
        H = {1}; x = m
        while x != 1: H.add(x); x = x*m % n
        if len(H) != 7: continue
        for u in range(1,n):
            P = sorted({u*h % n for h in H})
            if len(P) != 7: continue
            tr = check_P(n, P)
            if tr:
                found.append((n,P,len(tr))); print(n, P, len(tr), flush=True); break
        if found and found[-1][0]==n: break
