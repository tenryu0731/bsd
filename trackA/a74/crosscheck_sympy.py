# A-74 independent check over Q: U = span of coefficients of adj(xH+yW) l  (relaxed cyc+wt)
import sympy as sp, random
R=random.Random(11); x,y=sp.symbols('x y')
def symm(n,k):
    V=sp.Matrix(n,k,lambda i,j:R.randint(-5,5)); return V*sp.diag(*[R.choice([-3,-2,-1,1,2,3]) for _ in range(k)])*V.T
def altm(n,k):
    A=sp.zeros(n,n)
    for _ in range(k):
        a=sp.Matrix(n,1,lambda i,j:R.randint(-5,5)); b=sp.Matrix(n,1,lambda i,j:R.randint(-5,5)); A+=a*b.T-b*a.T
    return A
ok=0; tot=0
for s in range(2,7):
    for kH in (s, s-1):
        for kW in range(0, s//2+1):
            H=symm(s,kH); W=altm(s,kW) if kW else sp.zeros(s,s)
            l=sp.Matrix([1]+[0]*(s-1))
            M=x*H+y*W
            if sp.expand(M.det())==0: print(s,kH,2*kW,'det=0 (g>=1 in self-dual sense), skipped'); continue
            u=(M.adjugate()*l).applyfunc(sp.expand)
            coeffs=[[sp.Poly(e,x,y).coeff_monomial(x**(s-1-k)*y**k) for e in u] for k in range(s)]
            d=sp.Matrix(coeffs).rank()
            rH,rW=H.rank(),W.rank()
            pred=min(s, rW+1, rW+rH-s+2)
            tot+=1; ok+=(d==pred)
            print(f"s={s} rkH={rH} rkW={rW} dimU={d} pred={pred}")
print('match',ok,'/',tot)
