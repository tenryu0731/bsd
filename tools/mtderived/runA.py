# Phase A: tame mod p (Kurihara primes p||l-1, p||#E(F_l)), cyclotomic n, coefficients mod p^K
import hashlib  # B-15: table key includes the curve (was N,p only; 13502b/d and 6751b/c collided)
import sys, os, cypari2, subprocess
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","4"))*10**9, silent=True)
for f in ["kur.gp","weilP.gp","tab3.gp"]: pari('read("%s")'%f)
ai,g1,g2,p,nl=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5])
n=int(sys.argv[6]) if len(sys.argv)>6 else 2; K=4
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
pari(f'E=ellinit({ai}); Ps=[{pt(g1)},{pt(g2)}]')
N=int(pari('ellglobalred(E)[1]'))
tf=f"/home/user/b13/tabs/T{N}_{hashlib.md5(ai.replace(' ','').encode()).hexdigest()[:8]}_{p}_{K}.txt"; os.makedirs('/home/user/b13/tabs',exist_ok=True)
if not os.path.exists(tf): pari(f'[M,xp]=msfromell(E,1); mktab3({p**K},"{tf}")')
# canonical p-adic Gram / log_p(1+p)
PREC=10
s2=pari(f'ellpadics2(E,{p},{PREC})'); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
H=[[None,None],[None,None]]
for i in range(2):
    for j in range(2):
        h=pari(f'ellpadicheight(E,{p},{PREC},Ps[{i+1}],Ps[{j+1}])'); H[i][j]=(h[0]-s2*h[1])/lg
def red(x,k=1):
    if x==0: return 0
    return int(pari.lift(pari.Mod(pari.truncate(x),p**k))) if pari.valuation(x,p)>=0 else None
Hm=[[red(H[i][j]) for j in range(2)] for i in range(2)]
detH=H[0][0]*H[1][1]-H[0][1]**2
print("Ht",[str(H[0][0]),str(H[0][1]),str(H[1][1])]); print("vH",[int(pari.valuation(H[i][j],p)) for (i,j) in [(0,0),(0,1),(1,1)]],"vdet",int(pari.valuation(detH,p)),flush=True)
L=[];l=7
while len(L)<nl:
    l=int(pari(f'nextprime({l+1})'))
    if int(pari(f'kp({l},{p})')): L.append(l)
q=p**K
for l in L:
    B=[[int(pari(f'bwPQ({l},{p},Ps[{i+1}],Ps[{j+1}])'))*pow(((l-1)//p)%p,-1,p)%p for j in range(2)] for i in range(2)]
    g=int(pari(f'znprimroot({l})'))
    c=[int(x) for x in subprocess.run(["/home/user/b13/bin/theta2",str(p),str(K),tf,str(l),str(g),"1",str(n)],capture_output=True,text=True).stdout.split()]
    Rmix=(B[0][0]*Hm[1][1]+B[1][1]*Hm[0][0]-2*B[0][1]*Hm[0][1])%p
    xy=c[4]%p
    ratio = (xy*pow(Rmix,-1,p))%p if Rmix else ('z' if xy==0 else 'Z!')
    print(l,"B",B,"coef",c,"xy%p",xy,"Rmix",Rmix,"ratio",ratio,flush=True)
