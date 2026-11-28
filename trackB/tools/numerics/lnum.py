import mpmath as mp, sys
mp.mp.dps = 30
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def primes(N):
    s=[1]*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]:
            for j in range(i*i,N+1,i): s[j]=0
    return [i for i in range(N+1) if s[i]]
def Lval(n):
    N=32*n*n; K=int(12*mp.sqrt(N))+10
    a=[0]*(K+1); a[1]=1
    ap={}
    for p in primes(K):
        if p==2 or n%p==0: ap[p]=0
        else: ap[p]=-sum(legendre(x**3-n*n*x,p) for x in range(p))
    # multiplicative
    for k in range(2,K+1):
        m=k; 
        # factor
        p=2
        while m%p: p+=1
        e=0; mm=k
        while mm%p==0: mm//=p; e+=1
        # a_{p^e}
        A=[1,ap[p]]
        for j in range(2,e+1): A.append(ap[p]*A[-1]-(p if ap[p] is not None and not(p==2 or n%p==0) else 0)*A[-2])
        a[k]=A[e]*a[mm]
    s=mp.mpf(0)
    for k in range(1,K+1):
        if a[k]: s+=mp.mpf(a[k])/k*mp.exp(-2*mp.pi*k/mp.sqrt(N))
    return 2*s
q=mp.exp(-mp.pi)
def E1s(z):
    v=mp.pi*z
    return mp.pi*(z-mp.conj(z))+mp.pi*mp.jtheta(1,v,q,1)/mp.jtheta(1,v,q)
units=[1,1j,-1,-1j]
def eps(c):
    for u in units:
        d=(c-u)/(2+2j)
        if abs(d.real-round(d.real))<1e-9 and abs(d.imag-round(d.imag))<1e-9: return u
    return None
def S(n,mode):
    f=(2+2j)*n; tot=mp.mpc(0)
    for x in range(4*n):
        for y in range(4*n):
            if (x+y)%2==0: continue
            Nc=x*x+y*y
            ch=legendre(Nc,n)
            if ch==0: continue
            c=complex(x,y); u=eps(c)
            w = ch*(1/u if mode==0 else u)
            tot+=w*E1s(mp.mpc(x,y)/mp.mpc(f.real,f.imag))
    return tot/2
for n in [3,11,17,19,41,43,7,5]:
    L=Lval(n)
    s0=S(n,0); s1=S(n,1)
    print(n, mp.nstr(L,12), mp.nstr(s0,12), mp.nstr(s1,12), mp.nstr(L/s0.real if abs(s0)>1e-10 else 0,12) )
