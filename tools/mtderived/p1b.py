# P1/Q2 broad: v([y^2](theta_{p^3}) mod p^2) vs v(det H~) for all (N,p) with tables; both canonical and omega-component heights
import hashlib  # B-15: table key includes the curve (was N,p only; 13502b/d and 6751b/c collided)
import os, glob, subprocess, cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9, silent=True)
import sys; jobs=[l.split() for l in open(sys.argv[1])]
def pt(s):
    X,Y,Z=[int(v) for v in s.strip('[]').split(':')]; return f'[{X}/{Z},{Y}/{Z}]'
for t in jobs:
    tag,N,iso,ai,g1,g2,p=t; p=int(p)
    tf=f"tabs/T{N}_{hashlib.md5(ai.replace(' ','').encode()).hexdigest()[:8]}_{p}_4.txt"
    if not os.path.exists(tf): continue
    pari(f'E=ellinit({ai}); Ps=[{pt(g1)},{pt(g2)}]')
    PREC=12; s2=pari(f'ellpadics2(E,{p},{PREC})'); lg=pari(f'log(1+{p}+O({p}^{PREC}))')
    HH=[[pari(f'ellpadicheight(E,{p},{PREC},Ps[{i+1}],Ps[{j+1}])') for j in range(2)] for i in range(2)]
    def dv(f):
        H=[[f(HH[i][j])/lg for j in range(2)] for i in range(2)]; d=H[0][0]*H[1][1]-H[0][1]**2
        return int(pari.valuation(d,p)) if d!=0 else 99
    vc=dv(lambda h:h[0]-s2*h[1]); vo=dv(lambda h:h[0]); v1=dv(lambda h:h[1])
    c=[int(x) for x in subprocess.run(["./bin/theta2",str(p),"4",tf,"1","1","1","2"],capture_output=True,text=True).stdout.split()]
    y2=c[5]%(p*p); vy=2 if y2==0 else int(pari.valuation(y2,p))
    print(tag,N+iso,p,'v[y2]',vy,'vdet_can',vc,'vdet_omega',vo,'vdet_eta',v1,'OK' if vy==min(vc,2) else 'MISMATCH',flush=True)
