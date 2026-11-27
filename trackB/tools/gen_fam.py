# Generator: Lean proof that y^2 = x^3 - p^2 x has rank 0 for every prime p ≡ 3 (mod 8).
# Classes d = s * 2^a * p^b; every obstruction is a congruence mod 8 or 16 that depends only on
# p mod 16 (3 or 11), so it is checked by `decide` after substituting the residue.
import itertools, sys
from functools import lru_cache
CL=[(1,0,0),(-1,0,0),(1,1,0),(-1,1,0),(1,0,1),(-1,0,1),(1,1,1),(-1,1,1)]
def val(c,r): s,a,b=c; return s*(2**a)*(r**b)
def mul(c1,c2):
    return (c1[0]*c2[0],(c1[1]+c2[1])%2,(c1[2]+c2[2])%2),((c1[1]+c2[1])//2,(c1[2]+c2[2])//2)
def lean(c):
    s,a,b=c
    core={(0,0):"1",(1,0):"2",(0,1):"(p : ℤ)",(1,1):"2 * (p : ℤ)"}[(a,b)]
    return core if s>0 else f"-({core})"
def leank(k):
    a,b=k
    return {(0,0):"1",(1,0):"2",(0,1):"(p : ℚ)",(1,1):"2 * (p : ℚ)"}[(a,b)]
@lru_cache(None)
def single(a,b,c,m=16,p=2):
    for X,Y,Z in itertools.product(range(m),repeat=3):
        if (a*X*X+b*Y*Y-c*Z*Z)%m==0 and not(X%p==0 and Y%p==0 and Z%p==0): return False
    return True
@lru_cache(None)
def pair(a,b,c,d,e,m=8,p=2):
    for T,S,R,U in itertools.product(range(m),repeat=4):
        if all(v%p==0 for v in (T,S,R,U)): continue
        if (a*T*T+b*S*S-c*U*U)%m==0 and (d*R*R+e*T*T-c*U*U)%m==0: return False
    return True
A3=[((1,0,0),(1,0,0)),((-1,0,0),(-1,0,1)),((1,0,1),(1,1,0)),((-1,0,1),(-1,1,1))]
SIGN="  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim"
HDEC16="(by rcases h16 with h | h <;> push_cast [h] <;> decide)"
def gen(A, res, memname="memAP", LPname="LP", nm_=1):
    CN={1:"(p : ℤ)",2:"2 * (p : ℤ)"}[nm_]; C2N={1:"2 * (p : ℤ)",2:"4 * (p : ℤ)"}[nm_]
    SG=SIGN.replace("(n := (p : ℚ))", "(n := (p : ℚ))" if nm_==1 else "(n := 2 * (p : ℚ)) (by positivity)").replace("hp0 hy","hp0 hy" if nm_==1 else "hy")
    cases=[]
    for c1,c2 in itertools.product(CL,CL):
        if (c1,c2) in A: cases.append(f"  · exact {memname} p _ _ (by simp [{LPname}])"); continue
        if c1[0]!=c2[0]: cases.append(SG); continue
        c3,k=mul(c1,c2)
        d1,d2,d3=lean(c1),lean(c2),lean(c3)
        done=False
        for nm in ['12','31','32']:
            if all(single(*[x%16 for x in {'12':(val(c1,r),-val(c2,r),nm_*r),'31':(val(c3,r),-val(c1,r),nm_*r),'32':(val(c3,r),-val(c2,r),2*nm_*r)}[nm]]) for r in res):
                a,b,c={'12':(d1,f"-({d2})",CN),'31':(d3,f"-({d1})",CN),'32':(d3,f"-({d2})",C2N)}[nm]
                pre=f"no_conic_mod_rat 16 2 (by norm_num) (by norm_num) ({a}) ({b}) ({c}) {HDEC16}"
                if nm=='12': cases.append(f"  · exact ({pre} t s (by push_cast; linear_combination hxn')).elim")
                elif nm=='31': cases.append(f"  · exact ({pre} ({leank(k)} * Q) t (by push_cast; linear_combination -hR)).elim")
                else: cases.append(f"  · exact ({pre} ({leank(k)} * Q) s (by push_cast; linear_combination -hR + hxn')).elim")
                done=True; break
        if done: continue
        args=lambda r,m:(val(c1,r)%m,(-val(c2,r))%m,(nm_*r)%m,val(c3,r)%m,(-val(c1,r))%m,m)
        tail=f"t s ({leank(k)} * Q) (by push_cast; linear_combination hxn') (by push_cast; linear_combination -hR)).elim"
        if pair(*args(res[0],8)):
            cases.append(f"  · exact (no_pair_mod_rat 8 2 (by norm_num) (by norm_num) ({d1}) (-({d2})) ({CN}) ({d3}) (-({d1})) (by push_cast [h8']; decide) "+tail)
        else:
            assert all(pair(*args(r,16)) for r in res),(c1,c2)
            cases.append(f"  · exact (no_pair_mod_rat 16 2 (by norm_num) (by norm_num) ({d1}) (-({d2})) ({CN}) ({d3}) (-({d1})) {HDEC16} "+tail)
    return cases
if __name__=="__main__":
    open(sys.argv[1],'w').write("\n".join(gen(A3,(3,11)))+"\n")
