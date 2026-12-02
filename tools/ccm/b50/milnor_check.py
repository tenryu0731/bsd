# B-50: test (i) Milnor/Bayer-Fluckiger det formula det(T') = p'(1)p'(-1) mod squares
# and (ii) Artin-Tate square class, on X = E1 x E2 over F_q (non-isogenous, Tate known: Tate 1966).
# T' = H^1(E1) (x) H^1(E2) (1), unimodular, det 1  => prediction: p'(1)p'(-1) is a rational square.
import sympy as sp, itertools, sys
t=sp.symbols('t')
def sqclass(r):
    r=sp.Rational(r); s=sp.sign(r); n,d=abs(r.p),r.q
    f=sp.factorint(n*d); core=1
    for pr,e in f.items():
        if e%2: core*=pr
    return int(s)*core
res=[]
for q in [5,7,11,13]:
  for a1 in range(-int(2*q**.5),int(2*q**.5)+1):
    for a2 in range(a1+1,int(2*q**.5)+1):
      # char polys of Frob on H^1: x^2 - a x + q ; non-isogenous iff a1!=a2 (and a1!=-a2 for geometric, keep a1!=±a2)
      if a1==-a2: continue
      x,y=sp.symbols('x y')
      # eigenvalues products: poly whose roots are alpha*beta
      P1=x**2-a1*x+q; 
      # resultant trick: roots z=alpha*beta: Res_x(P1(x), x^2*P2(z/x))
      P2z=sp.expand(x**2*((t/x)**2-a2*(t/x)+q))
      R=sp.Poly(sp.resultant(P1,P2z,x),t)   # monic deg4, roots alpha_i beta_j
      # normalized p'(s) roots alpha beta/q
      pp=sp.Poly(sp.expand(R.as_expr().subs(t,q*t)/q**4),t)
      v1=pp.eval(1); vm1=pp.eval(-1)
      milnor=sqclass(v1*vm1)
      # Artin-Tate over F_q: disc NS = -1 (rho=2); predicted |disc NS|*|Br| = q^? * prod(1-ab/q) -> class of v1 up to sign and q
      at=sqclass(v1)
      res.append((q,a1,a2,milnor,at))
bad=[r for r in res if r[3]!=1]
print("cases",len(res),"Milnor-prediction failures",len(bad))
print("Artin-Tate class of p'(1) (should be in {±1,±q}):", sorted(set((r[0],r[4]) for r in res)))
