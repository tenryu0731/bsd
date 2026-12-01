# Q2/Q6: per curve: r (from outA), C_inf, alpha^3 mod p, [y^2](theta_{p^3}) vs r*det(H~)
import hashlib  # B-15: table key includes the curve (was N,p only; 13502b/d and 6751b/c collided)
import sys, os, re, glob, cypari2, subprocess
pari=cypari2.Pari(); pari.allocatemem(3*10**9, silent=True)
for f in ["kur.gp","cinf.gp","tab3.gp"]: pari('read("%s")'%f)
jobs={}
for l in open('/home/user/b13/jobsA.txt'):
    t=l.split(); jobs[(t[1]+t[2],t[6])]=t
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
for f in sorted(glob.glob('/home/user/b13/outA/ctl.*.txt')):
    nm=f.split('/')[-1].split('.'); key=(nm[1],nm[2])
    rs=[int(m[1]) for m in re.finditer(r'ratio (\d+)\n',open(f).read())]
    if not rs: continue
    r=rs[0]; t=jobs[key]; ai,g1,g2,p=t[3],t[4],t[5],int(t[6])
    pari(f'init({ai}); Ps=[{pt(g1)},{pt(g2)}]'); N=int(pari('ellglobalred(E)[1]'))
    Ci=float(pari(f'cinf({ai},Ps)[3]')); C=round(Ci)
    PREC=10; s2=pari(f'ellpadics2(E,{p},{PREC})'); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
    H=[[(lambda h:(h[0]-s2*h[1])/lg)(pari(f'ellpadicheight(E,{p},{PREC},Ps[{i+1}],Ps[{j+1}])')) for j in range(2)] for i in range(2)]
    d=H[0][0]*H[1][1]-H[0][1]**2; dm=int(pari.lift(pari.Mod(pari.truncate(d),p))) if pari.valuation(d,p)==0 else 0
    ap=int(pari(f'ellap(E,{p})')); al=pari(f'polrootspadic(x^2-({ap})*x+{p},{p},6)'); al=[a for a in al if pari.valuation(a,p)==0][0]
    a3=int(pari.lift(pari.Mod(pari.truncate(al**3),p)))
    tf=f"/home/user/b13/tabs/T{N}_{hashlib.md5(ai.replace(' ','').encode()).hexdigest()[:8]}_{p}_4.txt"
    c0=[int(x) for x in subprocess.run(["/home/user/b13/bin/theta2",str(p),"4",tf,"1","1","1","2"],capture_output=True,text=True).stdout.split()]
    y2=c0[5]%p
    print(key, 'r',r,'C_inf',round(Ci,4),'C*a^3 mod p',(C*a3)%p,'-C*a^3',(-C*a3)%p,'| [y2] mod p',y2,'r*detH',(r*dm)%p, flush=True)
