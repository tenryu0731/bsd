import cypari2, math
P = cypari2.Pari(); P.allocatemem(4*10**9)
AINV={'32a2':[0,0,0,-1,0],'27a3':[0,0,1,0,0],'389a1':[0,1,1,-2,0],'11a1':[0,-1,1,-10,-20],'37a1':[0,0,1,-1,0]}
cases = [('32a2',[5,13,17,29]),('27a3',[7,13,19,31]),('389a1',[5,7,11,13,17]),('11a1',[7,13,17]),('37a1',[5,7,11])]
def test(x, p, N, dmax=8):
    res=[]
    for d in range(1,dmax+1):
        pol = P.algdep(x, d)
        bound = p**(N/(2*(d+1)))/100
        cmax = max(abs(int(c)) for c in P.Vec(pol))
        # stability at 3/4 precision
        x2 = P('%s + O(%d^%d)' % (P.truncate(x), p, int(3*N/4)))
        pol2 = P.algdep(x2, d)
        stable = (pol2 == pol) or (pol2 == -pol)
        ok = cmax <= bound and stable and P.poldegree(pol)>=1
        if ok:
            return d, str(pol), cmax, bound
    return None
for name, ps in cases:
    E = P.ellinit(AINV[name]); print(name, 'N=', P.ellglobalred(E)[0], flush=True)
    for p in ps:
        ap = int(P.ellap(E,p))
        if ap % p == 0: print(name,p,'supersingular skip'); continue
        N = math.ceil(150/math.log10(p))
        s2 = P.ellpadics2(E,p,N)
        r = test(s2,p,N)
        print(name, 'p=',p, 'a_p=',ap, 'N=',N, 'valuation', P.valuation(s2,p), '->', r if r else 'not found up to deg 8', flush=True)
