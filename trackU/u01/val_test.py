# U-01 stage 2b: p-adic valuation of the normalized p-adic regulator of K_t (f = x^3 - t^2 x - 1).
# v = min over 2x2 minors of v_p( det [log_p(eps_i^N)/p] ) computed in O_K/p^M (p unramified, p not | index).
# v = 0  <=> Buchmann-Sands test passes at m = 2 (non-Wieferich type);  finite v <=> Leo(K,p).
import cypari2, sys
gp = cypari2.Pari(); gp.allocatemem(10**9)
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
M = int(sys.argv[2]) if len(sys.argv) > 2 else 8
defs = [
"lg(f,e,p,M)= my(F=factormod(f,p)[,1], N=1, R=Mod(1,p^M)*f, u, x1, s, pw); for(i=1,#F, N=lcm(N, p^poldegree(F[i])-1)); u = Mod(Mod(1,p^M)*lift(e), R)^N; x1 = Mod(lift(lift(u))-1 + O(p^M), f); s = 0; pw = x1; for(k=1, 3*M, s += (-1)^(k+1)*pw/k; pw *= x1); vector(3,j, polcoef(lift(s),j-1))",
"vreg(f,us,p,M)= my(L=[lg(f,us[1],p,M), lg(f,us[2],p,M)], best=M, d); for(a=1,3, for(b=a+1,3, d = L[1][a]*L[2][b]-L[1][b]*L[2][a]; if(d!=0, best=min(best, valuation(d,p)-2)))); best",
"run(t,PM,M)= my(f=x^3-t^2*x-1, bnf=bnfinit(f,1), d=poldisc(f), ix=bnf.index, us=vector(2,i,lift(bnf.fu[i])), out=List()); if(bnf.pol!=f, error(\"pol\")); forprime(p=5, PM, if(d%p==0 || ix%p==0, next); if(denominator(content(us[1]))%p==0 || denominator(content(us[2]))%p==0, next); my(v=vreg(f,us,p,M)); if(v>0 || t%p==0, listput(out,[p,v]))); [t, Vec(out)]",
]
for d in defs: gp(d)
for t in range(2, 8):
    print(gp(f'run({t},{PMAX},{M})'), flush=True)
