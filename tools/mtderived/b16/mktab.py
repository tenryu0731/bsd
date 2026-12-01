# Manin-symbol table mod p^4, keyed by curve label (B-15 lesson)
import sys, os, cypari2, time
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","12"))*10**9, silent=True)
pari('read("/home/user/b16/tab3.gp")')
lab,ai,p=sys.argv[1],sys.argv[2],int(sys.argv[3]); K=4
tf=f"/home/user/b16/tabs/T{lab}_{p}_{K}.txt"
t=time.time()
if not os.path.exists(tf):
    pari(f'E=ellinit({ai}); [M,xp]=msfromell(E,1); mktab3({p**K},"{tf}.tmp")'); os.rename(tf+'.tmp',tf)
print('ok',lab,p,round(time.time()-t,1),flush=True)
