# pick base curves: N0<=2000, 3∤N0, a3 not 0 mod 3, trivial torsion, distinct isogeny classes (by a_p vector)
import cypari2,random
pari=cypari2.Pari()
random.seed(5555); seen=set(); out=[]
while len(out)<600:
    a=[random.randint(0,1),random.randint(-1,1),random.randint(0,1),random.randint(-300,300),random.randint(-3000,3000)]
    try:
        E=pari.ellinit(a)
        if E.disc()==0: continue
        E=pari.ellinit(pari.ellminimalmodel(E)[:5])
    except Exception: continue
    N=int(pari.ellglobalred(E)[0])
    if N>20000 or N%3==0: continue
    if int(pari.ellap(E,3))%3==0: continue
    if int(pari.elltors(E)[0])!=1: continue
    if any(int(x)%3==0 for x in pari.ellisomat(E)[1][0]): continue
    sig=(N,tuple(int(pari.ellap(E,p)) for p in [5,7,11,13,17,19,23,29,31]))
    if sig in seen: continue
    seen.add(sig); out.append((N,[int(x) for x in E[:5]]))
out.sort()
for N,a in out: print(N,a)
