import sys, os, cypari2
import hashlib  # B-15: table key includes the curve (was N,p only; 13502b/d and 6751b/c collided)
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","12"))*10**9, silent=True)
pari('read("/home/user/b13/tab3.gp")')
ai,p=sys.argv[1],int(sys.argv[2]); K=4
pari(f'E=ellinit({ai})'); N=int(pari('ellglobalred(E)[1]'))
tf=f"/home/user/b13/tabs/T{N}_{hashlib.md5(ai.replace(' ','').encode()).hexdigest()[:8]}_{p}_{K}.txt"
if not os.path.exists(tf):
    pari(f'[M,xp]=msfromell(E,1); mktab3({p**K},"{tf}.tmp")'); os.rename(tf+'.tmp',tf)
print('ok',N,p)
