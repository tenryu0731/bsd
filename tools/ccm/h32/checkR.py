import sys; sys.path.insert(0,'.')
from ccm_lfun import *
mp.mp.dps = 50
E = pari.ellminimalmodel(pari.ellinit([0,1,1,-2,0])); lam2 = int(sys.argv[1])
L = mp.log(lam2); Nm = int(mp.ceil(18*L/(2*mp.pi)))
Q, idx, L, a = build(E, lam2, Nm)
M = len(idx)
# CCM basis V_n = (-1)^n e_n
S = mp.diag([(-1)**n for n in idx]); T = S*Q*S
D = mp.diag([n for n in idx])
C = D*T - T*D
sv = mp.svd_r(C, compute_uv=False)
print("singular values of DT-TD (top 4):", [mp.nstr(x,5) for x in sorted(sv, reverse=True)[:4]])
ev, V = mp.eigsy(T)
i0 = min(range(M), key=lambda i: ev[i]); xi = [V[k,i0] for k in range(M)]
print("eps_min", mp.nstr(ev[i0],6), "parity check", mp.nstr(max(abs(xi[k]-xi[M-1-k]) for k in range(M)),3))
# R(s)=sum xi_j/(j-s): numerator polynomial
from functools import reduce
def polymul(p,q):
    r=[mp.mpf(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
num=[mp.mpf(0)]*(M)
for k,j in enumerate(idx):
    p=[mp.mpf(1)]
    for m in idx:
        if m!=j: p=polymul(p,[mp.mpf(-m),mp.mpf(1)])  # (s - m), ascending coeffs
    p=[-x*xi[k] for x in p]  # xi_j/(j-s) = -xi_j/(s-j)
    for i,x in enumerate(p): num[i]+=x
# strip leading ~0
while abs(num[-1]) < mp.mpf(10)**(-40): num.pop()
roots = mp.polyroots(list(reversed(num)), maxsteps=400, extraprec=400)
roots = sorted(roots, key=lambda z: abs(z))
print("degree", len(num)-1)
print("smallest roots s (t=-a s):", [mp.nstr(z,8) for z in roots[:6]])
print("max |Im| among roots:", mp.nstr(max(abs(mp.im(z)) for z in roots),5))
