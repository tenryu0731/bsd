import math
def jac(a,n):
    a%=n; r=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in(3,5): r=-r
        a,n=n,a
        if a%4==3 and n%4==3: r=-r
        a%=n
    return r if n==1 else 0
def aco(x1,x2):
    if x1%2==0: return 0
    return x1 if (x1+x2)%4==1 else 0
ch8={1:1,3:-1,5:-1,7:1}
def run(n,even):
    m=n
    if even: cN=8*m
    else: cN=math.sqrt(32)*n
    b=2*math.pi/cN
    R=int(math.sqrt(60/b))+3
    tot=0; main={}
    for x1 in range(-R,R+1):
        for x2 in range(-R,R+1):
            N=x1*x1+x2*x2
            a=aco(x1,x2)
            if a==0: continue
            c=a*jac(N,m)
            if even: c*=ch8.get(N%8,0)
            tot+=c*math.exp(-b*N)/(b*N)
    return b,tot
for n in [3,11,19,43,59,67,83]: print('odd',n,run(n,False))
for m in [5,13,29,37,53]: print('2p',m,run(m,True))
