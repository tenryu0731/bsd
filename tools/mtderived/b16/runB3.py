# B-16 phase B (mod p^2): l = 1 mod p^2, a_l = 2 mod p^2; tame groups of order p^2, cyclotomic n=2.
# [x1x2y] mod p^2 vs v(H~(w,w)), w = lam1 x lam2 (loc vectors mod p^2)
import sys, os, json, itertools, subprocess, cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
for f in ["kur.gp","weilP.gp"]: pari('read("/home/user/b16/%s")'%f)
lab,ai,gs,p,nl=sys.argv[1],sys.argv[2],sys.argv[3].split(),int(sys.argv[4]),int(sys.argv[5])
lmax=int(sys.argv[6]) if len(sys.argv)>6 else 10**9
n=2; K=4; q2=p*p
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
H2=[[int(pari.lift(pari.Mod(pari.truncate(H[i][j]),p**4))) for j in range(3)] for i in range(3)]
def v(x,cap=2):
    x%=p**cap
    if x==0: return cap
    k=0
    while x%p==0: x//=p; k+=1
    return k
L=[];l=2;info={}
while len(L)<nl:
    l=int(pari(f'nextprime({l+1})'))
    if l>lmax: break
    if N%l==0 or (l-1)%q2: continue
    al=int(pari(f'ellap(E,{l})'))
    if (al-2)%q2: continue
    pari(f'El=ellinit(E,{l}); G=ellgroup(El,,1); m=G[1]')
    cyc=[int(x) for x in pari('G[2]')]
    a1=v(cyc[0],99); a2=v(cyc[1],99) if len(cyc)>1 else 0
    if a2>0: info[l]='noncyclic'; continue
    pa=p**a1
    pari(f'T=ellmul(El,G[3][1],G[2][1]/{pa})')
    lam=[int(pari(f'my(Q=ellmul(El,Ps[{i+1}]*Mod(1,{l}),m/{pa})); if(Q==[0],0,elllog(El,Q,T,{pa}))'))%q2 for i in range(3)]
    if all(x%p==0 for x in lam): info[l]='lam0'; continue
    info[l]={'lam':lam,'a1':a1}
    L.append(l)
rec={'lab':lab,'p':p,'H4':H2,'L':L,'info':{str(k):x for k,x in info.items()},'pair':{}}
for a,b in itertools.combinations(L,2):
    g1=int(pari.znprimroot(a).lift()); g2=int(pari.znprimroot(b).lift())
    o=subprocess.run(["/home/user/b16/bin/theta3",str(p),str(K),tf,str(a),str(g1),"2",str(b),str(g2),"2",str(n)],capture_output=True,text=True).stdout.split()
    t={k:int(x) for k,x in (s.split(':') for s in o)}
    l1=info[a]['lam']; l2=info[b]['lam']
    w=[(l1[1]*l2[2]-l1[2]*l2[1])%q2,(l1[2]*l2[0]-l1[0]*l2[2])%q2,(l1[0]*l2[1]-l1[1]*l2[0])%q2]
    Hw=sum(H2[i][j]*w[i]*w[j] for i in range(3) for j in range(3))
    rec['pair'][f'{a},{b}']={'t':t,'w':w,'vHw':v(Hw),'vw':min(v(x) for x in w),'v111':v(t['111'])}
    print(a,b,'w',w,'v(Hw)',v(Hw),'v[x1x2y]',v(t['111']),'low mod p^2',[t[k]%q2 for k in t if sum(map(int,k))<=2],file=sys.stderr,flush=True)
print(json.dumps(rec),flush=True)
