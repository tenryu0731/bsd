# one msfromell per curve, tables mod p^4 for all listed p (keyed by curve label)
import sys, os, cypari2, time
pari=cypari2.Pari(); pari.allocatemem(int(os.environ.get("MEM","12"))*10**9, silent=True)
pari('read("/home/user/b16/tab3.gp")')
lab,ai=sys.argv[1],sys.argv[2]; ps=[int(x) for x in sys.argv[3].split(',')]; K=4
todo=[p for p in ps if not os.path.exists(f"/home/user/b16/tabs/T{lab}_{p}_{K}.txt")]
if todo:
    t=time.time(); pari(f'E=ellinit({ai}); [M,xp]=msfromell(E,1);')
    for p in todo:
        tf=f"/home/user/b16/tabs/T{lab}_{p}_{K}.txt"; pari(f'mktab3({p**K},"{tf}.tmp")'); os.rename(tf+'.tmp',tf)
    print('ok',lab,todo,round(time.time()-t,1),flush=True)
