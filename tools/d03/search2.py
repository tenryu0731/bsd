# D-03 search: rank-2 curves (ellrank r=R=2) with N in [Nlo,Nhi], saturated gens, Sha_an.
# usage: python3 search2.py seed B4 B6 ncurves_target Nlo Nhi q   (full BSD data for all s>0 curves and a fraction q of s=0 curves; column 'w' = sampling weight)
import cypari2, random, time, math, sys, os
pari=cypari2.Pari(); pari.allocatemem(3*10**9, silent=True); pari.set_real_precision(38)
seed,B4,B6,target,Nlo,Nhi=[int(x) for x in sys.argv[1:7]]; q=float(sys.argv[7]); rsel=random.Random(seed+7)
OUT=f'/home/user/d03/out/s.{seed}.tsv'
random.seed(seed)
done=0; skip=0
if os.path.exists(OUT):
    done=sum(1 for _ in open(OUT))
tries=0; seen=set(); found=0
fo=open(OUT,'a')
while found<target:
    tries+=1
    a=[random.randint(0,1),random.randint(-1,1),random.randint(0,1),random.randint(-B4,B4),random.randint(-B6,B6)]
    try:
        E=pari.ellinit(a)
        if E.disc()==0: continue
        Em=pari.ellinit(pari.ellminimalmodel(E)[:5])
    except Exception: continue
    key=str(Em[:5]).replace(' ','')
    if key in seen: continue
    seen.add(key)
    gr=pari.ellglobalred(Em); N=int(gr[0])
    if not (Nlo<=N<=Nhi): continue
    try:
        rk=pari.ellrank(Em)
    except Exception: continue
    if int(rk[0])!=2 or int(rk[1])!=2: continue
    if int(rk[2])==0 and rsel.random()>=q: continue
    found+=1
    if found<=done: continue   # resume: deterministic RNG -> skip already written
    try:
        L=rk[3]; eff=0
        while len(L)<2 and eff<3:
            eff+=1; L=pari.ellrank(Em,eff)[3]
        if len(L)<2:
            fo.write(f'{key}\t{N}\tNOGENS\t{int(rk[2])}\n'); fo.flush(); continue
        S=pari.ellsaturation(Em,L,100)
        G=pari.ellheightmatrix(Em,S); R=pari.matdet(G)
        ar=pari.ellanalyticrank(Em)
        T=int(pari.elltors(Em)[0]); c=int(gr[2])
        om=Em.omega()[0]*(2 if Em.disc()>0 else 1)
        Lst=ar[1]/2 if int(ar[0])==2 else pari(0)
        sha=Lst*T*T/(om*R*c)
        gens=';'.join(f'{P[0]},{P[1]}' for P in S)
        fo.write('\t'.join(map(str,[key,N,int(ar[0]),int(rk[2]),T,c,float(om),float(Lst),float(R),float(sha),gens,(1.0 if int(rk[2])>0 else 1/q)]))+'\n'); fo.flush()
    except Exception as e:
        fo.write(f'{key}\t{N}\tERR\t{e!r}\n'); fo.flush()
print('done',seed,found,tries)
