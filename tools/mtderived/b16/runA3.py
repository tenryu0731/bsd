# B-16 phase A (mod p): rank 3, Kurihara primes l1,l2 (N=1), cyclotomic n=2.
# theta_{l1 l2 p^3} coefficients vs det(x1 B1 + x2 B2 + y H~) ; also theta_{l p^3} and theta_{p^3}
import sys, os, json, itertools, subprocess, cypari2
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","2"))*10**9, silent=True)
for f in ["kur.gp","weilP.gp"]: pari('read("/home/user/b16/%s")'%f)
lab,ai,gs,p,nl=sys.argv[1],sys.argv[2],sys.argv[3].split(),int(sys.argv[4]),int(sys.argv[5])
n=int(os.environ.get("NCYC", "1" if p>=5 else "2")); K=4
tf=f"/home/user/b16/tabs/T{lab}_{p}_{K}.txt"; assert os.path.exists(tf)
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
pari(f'E=ellinit({ai}); Ps=[{",".join(pt(g) for g in gs)}]')
N=int(pari('ellglobalred(E)[1]'))
PREC=10; s2=pari(f'ellpadics2(E,{p},{PREC})'); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
H=[[None]*3 for _ in range(3)]
for i in range(3):
    for j in range(i,3):
        h=pari(f'ellpadicheight(E,{p},{PREC},Ps[{i+1}],Ps[{j+1}])'); H[i][j]=H[j][i]=(h[0]-s2*h[1])/lg
def red(x,k=1):
    if x==0: return 0
    assert pari.valuation(x,p)>=0
    return int(pari.lift(pari.Mod(pari.truncate(x),p**k)))
Hm=[[red(H[i][j]) for j in range(3)] for i in range(3)]
H2=[[red(H[i][j],2) for j in range(3)] for i in range(3)]
def th(l1,l2):
    g1=int(pari.znprimroot(l1).lift()) if l1>1 else 1; g2=int(pari.znprimroot(l2).lift()) if l2>1 else 1
    o=subprocess.run(["/home/user/b16/bin/theta3",str(p),str(K),tf,str(l1),str(g1),"1",str(l2),str(g2),"1",str(n)],capture_output=True,text=True).stdout.split()
    return {k:int(v) for k,v in (s.split(':') for s in o)}
rec={'lab':lab,'p':p,'n':n,'H':H2,'theta_p3':th(1,1)}
L=[];l=7
while len(L)<nl:
    l=int(pari(f'nextprime({l+1})'))
    if int(pari(f'kp({l},{p})')): L.append(l)
Bs={}; lams={}
for l in L:
    s=pow(((l-1)//p)%p,-1,p)
    Bs[l]=[[int(pari(f'bwPQ({l},{p},Ps[{i+1}],Ps[{j+1}])'))*s%p for j in range(3)] for i in range(3)]
    lams[l]=[int(x) for x in pari(f'lam({l},{p},Ps)')]
rec['L']=L; rec['B']={str(l):Bs[l] for l in L}; rec['lam']={str(l):lams[l] for l in L}
rec['single']={str(l):th(l,1) for l in L}
rec['MMAX']=os.environ.get('MMAX','2e8')
rec['pair']={}
MMAX=float(os.environ.get("MMAX","2e8"))
for a,b in itertools.combinations(L,2):
    if a*b*p**(n+1)>MMAX: continue
    rec['pair'][f'{a},{b}']=th(a,b)
print(json.dumps(rec),flush=True)
