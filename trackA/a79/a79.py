# A-79: integrality lemma / anomalous index correction / falsification of Phi^alg (v_p(T_p)>=2 counts)
import cypari2, json, sys, time
pari=cypari2.Pari(); pari.allocatemem(5*10**9)
name=sys.argv[1]; PMAX=int(sys.argv[2]); BSDMAX=int(sys.argv[3]); out=sys.argv[4]
ai={'389a1':[0,1,1,-2,0],'5077a1':[0,0,1,-7,6]}[name]
E=pari.ellinit(ai); g=pari.ellglobalred(E); N=int(g[0])
gens=pari.ellsaturation(E,pari.ellrank(E)[3],100); r=len(gens)
tam=[int(pari.elllocalred(E,int(l))[3]) for l in pari.factor(N)[0]]
assert int(pari.ellorder(E,gens[0]))==0
done=set()
try:
    for l in open(out): done.add(json.loads(l)['p'])
except FileNotFoundError: pass
f=open(out,'a')
def vp(x,p):
    v=pari.valuation(x,p)
    return 10**6 if str(v)=='+oo' else int(v)
for p in pari.primes([5,PMAX]):
    p=int(p)
    if N%p==0 or p in done: continue
    ap=int(pari.ellap(E,p))
    if ap%p==0: continue  # supersingular
    if any(c%p==0 for c in tam): continue
    nE=p+1-ap; vE=vp(nE,p)
    idxv=0
    if vE>0:
        Ep=pari.ellinit(ai,p); m=nE//p**vE
        imgs=[]
        for P in gens:
            if vp(P[0],p)<0: imgs.append(True)
            else: imgs.append(bool(pari.ellmul(Ep,[pari.Mod(P[0],p),pari.Mod(P[1],p)],m)==pari('[0]')))
        # p-part cyclic of order p (p>=5): image trivial iff all m*P == O
        idxv = vE if all(imgs) else 0
    t=time.time(); R=pari.ellpadicregulator(E,p,r+6,gens); vR=vp(R,p)
    rec=dict(p=p,ap=ap,vE=vE,idx=idxv,vR=vR,vT=vR-r+2*vE-2*idxv,sec=round(time.time()-t,2))
    if p<BSDMAX:
        try:
            b=pari.ellpadicbsd(E,p,r+3); rec['bsd_r']=int(b[0]); rec['vLp']=vp(b[1],p); rec['vSha']=vp(b[1]/R,p)
        except Exception as e: rec['bsd_err']=str(e)[:60]
    f.write(json.dumps(rec)+'\n'); f.flush()
