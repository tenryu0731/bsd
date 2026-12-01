# base curves with a rational 3-isogeny: N0<=3000, 3∤N0, a3 not 0 mod 3, distinct isogeny classes
import cypari2,random
pari=cypari2.Pari()
random.seed(77); seen=set(); out=[]
tries=0
while len(out)<100 and tries<3000000:
    tries+=1
    a=[random.randint(0,1),random.randint(-1,1),random.randint(0,1),random.randint(-150,150),random.randint(-600,600)]
    try:
        E=pari.ellinit(a)
        if E.disc()==0: continue
        E=pari.ellinit(pari.ellminimalmodel(E)[:5])
    except Exception: continue
    N=int(pari.ellglobalred(E)[0])
    if N>6000 or N%3==0: continue
    if int(pari.ellap(E,3))%3==0: continue
    sig=(N,tuple(int(pari.ellap(E,p)) for p in [5,7,11,13,17,19,23,29,31]))
    if sig in seen: continue
    seen.add(sig)
    M=pari.ellisomat(E)[1]
    if not any(int(x)%3==0 for x in M[0]): continue
    if pari.ellisomat(E)[1].matsize()[0]>2 and False: continue
    out.append((N,[int(x) for x in E[:5]],int(pari.ellap(E,3)),int(pari.elltors(E)[0])))
out.sort()
for N,a,a3,t in out: print(N,a,'#',a3,t)
