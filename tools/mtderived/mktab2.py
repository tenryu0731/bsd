import sys, os, cypari2
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","12"))*10**9, silent=True)
pari('read("/home/user/b13/tab3.gp")')
ai,p,tf=sys.argv[1],int(sys.argv[2]),sys.argv[3]; K=4
pari(f'E=ellinit({ai})')
if not os.path.exists(tf):
    pari(f'[M,xp]=msfromell(E,1); mktab3({p**K},"{tf}.tmp")'); os.rename(tf+'.tmp',tf)
print('ok',tf)
