# Phase B: tame mod p^2 (l = 1 mod p^2, a_l = 2 mod p^2), cyclotomic n=2, [xy] mod p^2 vs v(H~(w_l,w_l)); also [y^2] at level p^3 vs det H~
import hashlib  # B-15: table key includes the curve (was N,p only; 13502b/d and 6751b/c collided)
import sys, os, cypari2, subprocess
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","4"))*10**9, silent=True)
for f in ["kur.gp","tab3.gp"]: pari('read("%s")'%f)
ai,g1,g2,p,nl=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5])
n=2; K=4; q=p**K
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
pari(f'E=ellinit({ai}); Ps=[{pt(g1)},{pt(g2)}]')
N=int(pari('ellglobalred(E)[1]'))
tf=f"/home/user/b13/tabs/T{N}_{hashlib.md5(ai.replace(' ','').encode()).hexdigest()[:8]}_{p}_{K}.txt"; os.makedirs('/home/user/b13/tabs',exist_ok=True)
if not os.path.exists(tf): pari(f'[M,xp]=msfromell(E,1); mktab3({q},"{tf}")')
PREC=10
s2=pari(f'ellpadics2(E,{p},{PREC})'); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
H=[[(lambda h:(h[0]-s2*h[1])/lg)(pari(f'ellpadicheight(E,{p},{PREC},Ps[{i+1}],Ps[{j+1}])')) for j in range(2)] for i in range(2)]
v=lambda x: int(pari.valuation(x,p)) if x!=0 else 99
detH=H[0][0]*H[1][1]-H[0][1]**2
e1=min(v(H[0][0]),v(H[0][1]),v(H[1][1])); dv=v(detH)
c0=[int(x) for x in subprocess.run(["/home/user/b13/bin/theta2",str(p),str(K),tf,"1","1","1",str(n)],capture_output=True,text=True).stdout.split()]
y2=c0[5]%(p**n)
print("e1",e1,"vdet",dv,"theta_p3",c0,"v[y2]modp^n",v(y2) if y2 else ">=%d"%n,flush=True)
ap=int(pari(f'ellap(E,{p})'))
L=[];l=2
while len(L)<nl:
    l=int(pari(f'nextprime({l+1})'))
    if N%l==0 or (l-1)%(p*p): continue
    al=int(pari(f'ellap(E,{l})'))
    if (al-2)%(p*p): continue
    L.append(l)
for l in L:
    pari(f'El=ellinit(E,{l}); G=ellgroup(El,,1); m=G[1]')
    cyc=[int(x) for x in pari('G[2]')]
    a1=int(pari.valuation(cyc[0],p)); a2=int(pari.valuation(cyc[1],p)) if len(cyc)>1 else 0
    lam=None
    if a2==0:
        pa=p**a1
        pari(f'T=ellmul(El,G[3][1],G[2][1]/{pa})')
        lam=[int(pari(f'my(Q=ellmul(El,Ps[{i+1}]*Mod(1,{l}),m/{pa})); if(Q==[0],0,elllog(El,Q,T,{pa}))'))%(p*p) for i in range(2)]
        w=(lam[1],-lam[0])
        Hw=H[0][0]*w[0]**2+2*H[0][1]*w[0]*w[1]+H[1][1]*w[1]**2
        vw=min(v(Hw),2); vl=min(v(lam[0]),v(lam[1]),2) if (lam[0] or lam[1]) else 2
    g=int(pari(f'znprimroot({l})'))
    c=[int(x) for x in subprocess.run(["/home/user/b13/bin/theta2",str(p),str(K),tf,str(l),str(g),"2",str(n)],capture_output=True,text=True).stdout.split()]
    xy=c[4]%(p*p); vxy=min(v(xy),2) if xy else 2
    print(l,"cyc_pval",(a1,a2),"lam",lam,"v_lam",vl if lam else None,"v_H(w,w)",vw if lam else None,"xy",xy,"v[xy]",vxy,"low",[x%(p*p) for x in c[:4]],flush=True)
