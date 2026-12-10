# I-41: local factors E_l[L_l(E,1)] for the I-04 form y^2+a1xy+a3y = x(x-a)(x-b), Haar on (a1,a,b,a3) mod l
# (non-minimal models at l ignored: density O(l^-2)). Also E[a_l], E[a_l^2].
import numpy as np, sys
def stats(l):
    # count #E_t(F_l) for all t=(a1,a,b,a3) in F_l^4 by direct count over (x,y)
    x=np.arange(l); y=np.arange(l)
    X,Y=np.meshgrid(x,y,indexing='ij')
    tot_a=0.0; tot_a2=0.0; totL=0.0; n=0
    for a in range(l):
        for b in range(l):
            cub=(X*(X-a)*(X-b))%l
            for a1 in range(l):
                base=(Y*Y+a1*X*Y-cub)%l   # need base + a3*Y == 0
                # for each a3 count solutions: for Y!=0 unique a3 = -base/Y ; Y==0 needs base==0
                cnt=np.zeros(l,dtype=np.int64)
                Yn=Y[:,1:]; bn=base[:,1:]
                inv=np.array([pow(int(v),l-2,l) for v in range(1,l)])
                a3v=(-bn*inv[None,:])%l
                cnt+=np.bincount(a3v.ravel(),minlength=l)
                z=int((base[:,0]==0).sum())
                cnt+=z
                for a3 in range(l):
                    N=cnt[a3]+1
                    at=l+1-N
                    # discriminant zero? test singularity via generic formula using pari-free check: compute disc
                    b2=a1*a1+4*(-(a+b)); b4=2*(a*b)+a1*a3; b6=a3*a3; b8=a1*a1*0+4*(-(a+b))*0
                    a2=-(a+b); a4=a*b; a6=0
                    b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
                    D=(-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6)%l
                    if D!=0: L=1.0/(1-at/l+1.0/l)
                    else:
                        L=1.0/(1-at/l) if at!=0 else 1.0
                    tot_a+=at; tot_a2+=at*at; totL+=L; n+=1
    return tot_a/n, tot_a2/n, totL/n
if __name__=="__main__":
    import math
    P=1.0
    for l in [int(v) for v in sys.argv[1:]]:
        ea,ea2,eL=stats(l)
        f=eL/(1-1/l)**2; P*=f
        print(f"l={l} E[a]={ea:.5f} (pred -2+3/l-1/l^2={-2+3/l-1/l**2:.5f}) E[a^2]/l={ea2/l:.4f} E[L_l(1)]={eL:.6f} factor={f:.6f} partial={P:.6f}",flush=True)
