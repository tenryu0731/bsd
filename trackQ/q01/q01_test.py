# Q-01 falsification tests T-a, T-b, T-c (predictions recorded in log/Q.md Q1 before running)
import sys, time; sys.path.insert(0,'/mnt/project-files/bsd-research/trackQ/q01')
from q01_lib import *
CMJ={0,1728,-3375,8000,-32768,54000,287496,-884736,-12288000,16581375,-884736000,-147197952000,-262537412640768000}
primes=[int(q) for q in P.primes([5,1999])]
out=open(sys.argv[1],'w')
def pr(*a):
    print(*a,file=out,flush=True)
# ---- T-b: number of F_p-rational roots of Z_p
tot=0; cnt=0; hist={}
roots={}
for p in primes:
    Z=P('Zp')(p); r=[int(P.lift(w)) for w in P.polrootsmod(P.lift(Z),p)]
    roots[p]=r; tot+=len(r); cnt+=1; hist[len(r)]=hist.get(len(r),0)+1
pr('T-b primes',cnt,'mean #F_p-roots of Z_p',round(tot/cnt,3),'hist',sorted(hist.items()))
sub=[p for p in primes if p>1000]
pr('T-b p>1000 mean', round(sum(len(roots[p]) for p in sub)/len(sub),3))
# ---- T-a: no uniform identity (lemma Q0): build integer j* with v_p(u)>=2
def uval(E,p,n=4):
    if P.ellap(E,p)%p==0: return None
    return P('uroot')(E,p,n)
ta_ok=0; ta_bad=0
for p in [q for q in primes if q<=100]:
    for a in roots[p]:
        u0=uval(famE(a),p); u1=uval(famE(a+p),p)
        if u0 is None or u1 is None: pr('T-a skip',p,a); continue
        s=P.lift(P('Mod')(P.truncate((u1-u0)/p),p)); c=P.lift(P('Mod')(P.truncate(u0/p),p))
        t=int(P.lift(-P('Mod')(c,p)/P('Mod')(s,p)))
        js=a+p*t
        if js in CMJ: js+=p*p
        u=uval(famE(js),p); v=int(P.valuation(u,p))
        ok = v>=2; ta_ok+=ok; ta_bad+=(not ok)
        pr('T-a p',p,'root',a,'j*',js,'v_p(u)',v,'OK' if ok else 'FAIL')
pr('T-a summary ok',ta_ok,'fail',ta_bad)
# ---- T-c: fixed non-CM curves across p
curves=[('389a1',[0,1,1,-2,0]),('11a1',[0,-1,1,-10,-20]),('37a1',[0,0,1,-1,0]),('5077a1',[0,0,1,-7,6])]
ab=[(a,b) for a in range(-6,7) for b in range(1,8)]
seen=set()
for a,b in ab:
    if 4*a**3+27*b**2==0: continue
    E=P.ellinit([0,0,0,a,b]); jv=E[12]
    if jv in seen or (P.denominator(jv)==1 and int(jv) in CMJ): continue
    seen.add(jv); curves.append(('s(%d,%d)'%(a,b),[0,0,0,a,b]))
    if len(curves)>=34: break
nhit=0; nhit2=0; nell=0; expect=0.0; ngood=0
for name,ai in curves:
    Es,E0=shortE(ai); jv=E0[12]; D=P.numerator(E0[11])  # E0[11]=disc
    hits=[]; ell=[]
    for p in primes:
        if int(D)%p==0: continue
        if P.denominator(jv)%p==0: continue
        Ep=Es
        if P.ellap(E0,p)%p==0: continue
        ngood+=1
        jm=int(P.lift(P('Mod')(jv,p)))
        expect+=len(roots[p])/p
        if jm in (0,1728%p):
            u=P('uroot')(Es,p,4); ell.append((p,int(P.valuation(u,p)))); continue
        if jm in roots[p]:
            u=P('uroot')(Es,p,5); v=int(P.valuation(u,p))
            hits.append((p,v,int(P.lift(P('Mod')(P.truncate(u/p),p))) if v==1 else None))
            nhit+=1; nhit2+=(v>=2)
        else:
            # spot check: v_p(u)=0 expected (independent of Z_p) for p<200
            if p<200:
                u=P('uroot')(Es,p,3)
                if P.valuation(u,p)!=0: pr('MISMATCH',name,p)
    nell+=len(ell)
    pr('T-c',name,'j=',jv,'hits',hits,'elliptic-class p (v)',ell)
pr('T-c summary curves',len(curves),'good ordinary (E,p)',ngood,'hits',nhit,'expected',round(expect,2),'v>=2',nhit2,'elliptic-class p',nell)
