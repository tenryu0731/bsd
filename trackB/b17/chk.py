import cypari2; pari=cypari2.Pari(); pari.allocatemem(2*10**9,silent=True)
def leg(a,p):
    a%=p; return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
def det(E,p,P,prec=10):
    s2=pari.ellpadics2(E,p,prec)
    H=[[None]*2 for _ in range(2)]
    for i in range(2):
        for j in range(2):
            h=pari.ellpadicheight(E,p,prec,P[i],P[j]); H[i][j]=h[0]-s2*h[1]
    d=H[0][0]*H[1][1]-H[0][1]*H[1][0]; v=int(pari.valuation(d,p)); return v,int(pari.truncate(d*pari(p)**(-v)))%p
# basis change check (389a, 433a, 709a)
for a,gs in [('[0,1,1,-2,0]',['[-1,1]','[0,0]']),]:
    E=pari.ellinit(pari(a)); P=[pari(g) for g in gs]
    Q=[pari.elladd(E,P[0],P[1]), pari.elladd(E,P[0],pari.ellmul(E,P[1],2))]
    for p in [5,7,11,101,199]:
        print('389a',p,det(E,p,P),det(E,p,Q))
# 389a extension: (#E/p) correlation for p in 300..1000
E=pari.ellinit(pari('[0,1,1,-2,0]')); P=[pari('[-1,1]'),pari('[0,0]')]
s=0;n=0
for p in [int(x) for x in pari.primes([301,1000])]:
    ap=int(pari.ellap(E,p))
    if ap%p in (0,1): continue
    v,u=det(E,p,P); e=leg(u,p); f=leg(p+1-ap,p); s+=e*f; n+=1
print('389a p in 301..1000: sum eps*(#E/p)',s,'n',n,'z',s/n**.5)
