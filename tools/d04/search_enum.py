# D-04 enumeration (no replacement): all (base, d) with d = ±q, ±4q, ±8q (q odd prime), gcd(d,3N0)=1, root number +1,
# a3 of twist not 0,1 mod 3, N in [Nlo,Nhi]; worker w of W takes every W-th pair. Global dedupe by minimal ainvs.
# usage: python3 search_enum.py w W Nlo Nhi basesfile tag
import cypari2, sys, os, glob
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.set_real_precision(38); pari.default("nbthreads",1)
w,W=int(sys.argv[1]),int(sys.argv[2]); Nlo=float(sys.argv[3]); Nhi=float(sys.argv[4]); BF=sys.argv[5]; tag=sys.argv[6]
bases=[]
for line in open(BF):
    N0,rest=line.split(' ',1); E0=pari.ellinit(eval(rest)); bases.append((int(N0),E0,int(pari.ellap(E0,3))))
seen=set()
for fn in glob.glob('out/t.*.tsv')+glob.glob('old/out0/t.*.tsv'):
    for l in open(fn):
        f=l.split('\t')
        if len(f)>11: seen.add(f[11])
OUT=f'out/t.{tag}{w}.tsv'; os.makedirs('out',exist_ok=True)
fo=open(OUT,'a'); fc=open(f'out/c.{tag}{w}.tsv','a')
donec=set(l.split('\t')[0] for l in open(f'out/c.{tag}{w}.tsv')) if os.path.exists(f'out/c.{tag}{w}.tsv') else set()
donet=set(l.split('\t')[0] for l in open(OUT)) if os.path.exists(OUT) else set()
pairs=[]
for bi,(N0,E0,a30) in enumerate(bases):
    dmin=int((Nlo/N0)**0.5)//8; dmax=int((Nhi/N0)**0.5)+1
    for q in pari.primes([max(5,dmin),dmax]):
        q=int(q)
        for m in (1,4,8):
            for sg in (1,-1):
                d=sg*m*q
                if abs(d)<(Nlo/N0)**0.5/2 or abs(d)>dmax: continue
                pairs.append((bi,d))
pairs.sort(key=lambda t:(abs(t[1]),t[0],t[1]), reverse=os.environ.get("REV")=="1")
print('pairs',len(pairs),flush=True)
idx=0
for (bi,d) in pairs:
    idx+=1
    if idx%W!=w: continue
    N0,E0,a30=bases[bi]; key=f'{tag}{bi}:{d}'
    if key in donec or key in donet: continue
    if not pari.isfundamental(d) or pari.gcd(d,3*N0)!=1: continue
    if (int(pari.kronecker(d,3))*a30)%3 in (0,1): continue
    E=pari.ellinit(pari.ellminimalmodel(pari.elltwist(E0,d))[:5])
    ainv=','.join(str(x) for x in E[:5])
    if ainv in seen: continue
    seen.add(ainv)
    if int(pari.ellrootno(E))!=1: continue
    gr=pari.ellglobalred(E); N=int(gr[0])
    if not (Nlo<=N<=Nhi): continue
    try: rk=pari.ellrank(E)
    except Exception: continue
    if not (int(rk[0])==2 and int(rk[1])==2):
        fc.write(f'{key}\t{N}\t{int(rk[0])}\t{int(rk[1])}\t{int(rk[2])}\n'); fc.flush(); continue
    try:
        L=rk[3]; eff=0
        while len(L)<2 and eff<4:
            eff+=1; L=pari.ellrank(E,eff)[3]
        if len(L)<2:
            fo.write(f'{key}\t{N}\tNOGENS\t{int(rk[2])}\n'); fo.flush(); continue
        S=pari.ellsaturation(E,L,100)
        R=pari.matdet(pari.ellheightmatrix(E,S))
        ar=pari.ellanalyticrank(E)
        T=int(pari.elltors(E)[0]); c=int(gr[2])
        om=E.omega()[0]*(2 if E.disc()>0 else 1)
        Lst=ar[1]/2 if int(ar[0])==2 else pari(0)
        sha=Lst*T*T/(om*R*c)
        gens=';'.join(f'{P[0]},{P[1]}' for P in S)
        fo.write('\t'.join(map(str,[key,N,int(ar[0]),int(rk[2]),T,c,float(om),float(Lst),float(R),float(sha),gens,ainv,N0,d]))+'\n'); fo.flush()
    except Exception as e:
        fo.write(f'{key}\t{N}\tERR\t{e!r}\n'); fo.flush()
print('done',w,flush=True)
