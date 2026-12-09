# U-01 stage 2: Buchmann-Sands m=2 test (Fermat quotients of fundamental units mod p)
# for K_t = Q(lambda), f_t = x^3 - t^2 x - 1. Positive control: p | t (FJ Thm 6.5).
# Counts Wieferich-type failures (rank < 2 mod p) for p not dividing t.
import cypari2, sys
gp = cypari2.Pari(); gp.allocatemem(10**9)
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**4
DEFS = r'''
fq(f,e,p)= my(F=factormod(f,p)[,1], N=1, u, q);
  for(i=1,#F, N=lcm(N, p^poldegree(F[i])-1));
  u = Mod(Mod(1,p^2)*lift(e), Mod(1,p^2)*f)^N; q = lift(lift(u)) - 1;
  vector(3,j, (polcoef(q,j-1)/p) % p);
run(t,PM)= my(f=x^3-t^2*x-1, bnf=bnfinit(f,1), fu=bnf.fu, d=poldisc(f), ix=bnf.index, fails=List(), pt=List(), ch=0, us, M, r);
  if(bnf.pol!=f, error("pol changed"));
  us = vector(#fu,i, lift(fu[i]));
  forprime(p=5, PM, if(d%p==0 || ix%p==0, next);
    if(denominator(content(us[1]))%p==0 || denominator(content(us[2]))%p==0, next);
    M = Mat([fq(f,us[1],p)~, fq(f,us[2],p)~]); r = matrank(Mod(1,p)*M); ch++;
    if(t%p==0, listput(pt,[p,r]), if(r<2, listput(fails,p))));
  [t, d, ix, bnfcertify(bnf), ch, Vec(pt), Vec(fails)];
'''
_parts = DEFS.strip().split('\nrun(')
gp(' '.join(_parts[0].split('\n')))
gp('run(' + ' '.join(_parts[1].split('\n')))
tot = 0
for t in range(2, 8):
    res = gp(f'run({t},{PMAX})')
    tot += len(res[6])
    print(f"t={res[0]} disc={res[1]} index={res[2]} certified={res[3]} checked={res[4]} p|t(p,rank)={res[5]} fails(p∤t)={res[6]}", flush=True)
print("total fails", tot)
