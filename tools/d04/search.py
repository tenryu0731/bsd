# D-04: rank-2 quadratic twists E0^(d), N in [Nlo,Nhi]; record BSD data (Sha_an) for every r=R=2 twist.
# usage: python3 search.py seed Nlo Nhi hours   (append to out/t.<seed>.tsv; resumable: skips keys already written)
import cypari2, random, time, sys, os, signal
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.set_real_precision(38); pari.default("nbthreads",1)
seed=int(sys.argv[1]); Nlo=float(sys.argv[2]); Nhi=float(sys.argv[3]); hours=float(sys.argv[4]); BF=sys.argv[5] if len(sys.argv)>5 else 'bases.txt'; PRIME=len(sys.argv)>6 and sys.argv[6]=='prime'
bases=[]
for line in open(BF):
    N0,rest=line.split(' ',1); E0=pari.ellinit(eval(rest)); bases.append((int(N0),E0,int(pari.ellap(E0,3))))
OUT=f'out/t.{seed}.tsv'; os.makedirs('out',exist_ok=True)
seen=set()
if os.path.exists(OUT):
    for l in open(OUT): seen.add(l.split('\t')[0])
fo=open(OUT,'a'); fc=open(f'out/c.{seed}.tsv','a')
rng=random.Random(seed*1000+len(seen)); t0=time.time(); tried=0; r2=0
while time.time()-t0<hours*3600:
    bi=rng.randrange(len(bases)); N0,E0,a30=bases[bi]
    dmax=int((Nhi/N0)**0.5); dmin=int((Nlo/N0)**0.5)+1
    d=rng.randint(dmin,dmax)*rng.choice([-1,1])
    if not pari.isfundamental(d) or pari.gcd(d,3*N0)!=1: continue
    if PRIME:
        q=abs(d)
        while q%2==0: q//=2
        if not pari.isprime(q): continue
    if (int(pari.kronecker(d,3))*a30)%3 in (0,1): continue   # need good ordinary non-anomalous at 3
    E=pari.ellinit(pari.ellminimalmodel(pari.elltwist(E0,d))[:5])
    if int(pari.ellrootno(E))!=1: continue
    gr=pari.ellglobalred(E); N=int(gr[0])
    if not (Nlo<=N<=Nhi): continue
    key=f'{BF[5:-4] or "g"}{bi}:{d}'
    if key in seen: continue
    seen.add(key); tried+=1
    try: rk=pari.ellrank(E)
    except Exception: continue
    if not (int(rk[0])==2 and int(rk[1])==2):
        fc.write(f'{key}\t{N}\t{int(rk[0])}\t{int(rk[1])}\t{int(rk[2])}\n'); continue
    r2+=1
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
        ainv=','.join(str(x) for x in E[:5])
        fo.write('\t'.join(map(str,[key,N,int(ar[0]),int(rk[2]),T,c,float(om),float(Lst),float(R),float(sha),gens,ainv,N0,d]))+'\n'); fo.flush()
    except Exception as e:
        fo.write(f'{key}\t{N}\tERR\t{e!r}\n'); fo.flush()
    fc.flush()
print('done',seed,tried,r2,time.time()-t0)
