# H-42: bookkeeping check for "lemma half" (shift = b/2) and the square-root obstruction.
# (1) For a pure object of weight w over a base of dimension b (b=1: ring of integers, b=0: finite field),
#     Tate point = w/2 + b, center = (w+b)/2, shift = b/2. Twisting by a rank-1 object of weight k
#     (k in (1/2)Z, i.e. even a hypothetical half twist) moves both points by k/2.
# (2) Leray along C -> Spec F_q: K-object of weight w (b=1) -> F_q-object of weight w+1 (b=0);
#     center is preserved and the shift becomes 0; a half twist is needed only when w+1 is odd.
# (3) chi_cyc restricted to mu_{l-1} = (Z/l)^x has no square root: no hom psi:(Z/l)^x -> C^x with psi(x)^2 = omega(x)
#     (omega = Teichmuller, injective). Checked by brute force on characters of the cyclic group.
from fractions import Fraction as F
from itertools import product
def pts(w,b): return (F(w,2)+b, F(w+b,2))
ok=True
for b in (0,1):
    for w2 in range(0,9):            # w in (1/2)Z, w = w2/2
        w=F(w2,2)
        for k2 in range(-4,5):       # twist weight k in (1/2)Z
            k=F(k2,2)
            t0,c0=pts(w,b); t1,c1=pts(w+k,b)
            ok &= (t0-c0==F(b,2)) and (t1-c1==F(b,2)) and (t1-t0==k/2) and (c1-c0==k/2)
print("(1) shift = b/2 and twist-invariant for all w,k in (1/2)Z:", ok)
lr=[]
for w in range(0,6):
    tK,cK=pts(w,1); tF,cF=pts(w+1,0)
    lr.append((w, cK, cF, tF-cF, "half twist needed" if (w+1)%2 else "integer Tate class"))
print("(2) Leray w -> w+1 (center_K, center_Fq, shift_Fq, note):"); [print("   ",r) for r in lr]
# (3) characters of cyclic group Z/n (n=l-1 even) are j -> zeta_n^{a j}; omega corresponds to a=1.
res=[]
for l in (3,5,7,11,13,17,19,23):
    n=l-1
    sols=[a for a in range(n) if (2*a)%n==1%n]
    res.append((l,len(sols)))
print("(3) #{psi on (Z/l)^x : psi^2 = omega}:",res)
# (3') with a finite-order fudge: psi^2 = omega * eps, eps quadratic (a_eps = n/2): solutions exist
res2=[(l,len([a for a in range(l-1) if (2*a)%(l-1)==(1+(l-1)//2)%(l-1)])) for l in (3,5,7,11,13)]
print("(3') psi^2 = omega*eps (eps the quadratic char):",res2," (exists iff (l-1)/2 odd, i.e. l=3 mod 4)")
