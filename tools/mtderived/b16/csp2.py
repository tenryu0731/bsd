# Model H_A: is there a symmetric A_l (one per Kurihara prime l) with
#  theta_{p^3}          = c * (-1)^k-signed det(-yH)        -> c from [y^3]
#  theta_{l p^3}        = c * (terms of det(x A_l - y H) containing x)
#  theta_{l1 l2 p^3}    = c * (terms of det(x1 A1 + x2 A2 - y H) containing x1 and x2)   (mod p, mod I^4)
# brute force over F_p (p=5,7); report #solutions per l and global consistency, and A_l - B_l
import sys, json, itertools, numpy as np
r=json.load(open(sys.argv[1])); p=r['p']; H=np.array(r['H'])%p
def sym_all():
    v=np.array(list(itertools.product(range(p),repeat=6)))
    A=np.zeros((len(v),3,3),dtype=np.int64)
    idx=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
    for t,(i,j) in enumerate(idx): A[:,i,j]=v[:,t]; A[:,j,i]=v[:,t]
    return A
def det(A): return np.round(np.linalg.det(A.astype(float))).astype(np.int64)%p if False else (
    A[...,0,0]*(A[...,1,1]*A[...,2,2]-A[...,1,2]*A[...,2,1])-A[...,0,1]*(A[...,1,0]*A[...,2,2]-A[...,1,2]*A[...,2,0])+A[...,0,2]*(A[...,1,0]*A[...,2,1]-A[...,1,1]*A[...,2,0]))%p
def adj(A):
    C=np.zeros_like(A)
    for i in range(3):
        for j in range(3):
            m=np.delete(np.delete(A,j,axis=-2),i,axis=-1)  # adj[i][j] = (-1)^{i+j} M_{ji}
            C[...,i,j]=((-1)**(i+j))*(m[...,0,0]*m[...,1,1]-m[...,0,1]*m[...,1,0])
    return C%p
def tr(X,Y): return np.einsum('...ij,...ji->...',X,Y)%p
c=None
y3=r['theta_p3']['003']%p; dH=int(det(H[None])[0])
c = (-y3)*pow(dH,-1,p)%p if dH else None
if c is None: print(r['lab'],p,'det H = 0 mod p: skip'); sys.exit()
AL=sym_all(); dA=det(AL); adjA=adj(AL); adjH=adj(H[None])[0]
cand={}
for l in r['L']:
    t=r['single'][str(l)]
    ok=(c*dA%p==t['300']%p)&((-c*tr(adjA,H[None]))%p==t['201']%p)&((c*tr(adjH[None],AL))%p==t['102']%p)
    cand[l]=np.nonzero(ok)[0]
print(r['lab'],'p',p,'c',c,'cands',{l:len(v) for l,v in cand.items()})
def mixed(A1,A2):  # coefficient of x1 x2 y in det(x1A1+x2A2+yH)
    f=lambda X: det(X)
    return (f(A1+A2+H)-f(A1+A2)-f(A1+H)-f(A2+H)+f(A1)+f(A2)+f(H[None]))%p
ok_pairs={}
for a,b in itertools.combinations(r['L'],2):
    t=r['pair'][f'{a},{b}']
    I=cand[a]; J=cand[b]
    A1=AL[I][:,None]; A2=AL[J][None,:]
    A1b=np.broadcast_to(A1,(len(I),len(J),3,3)); A2b=np.broadcast_to(A2,(len(I),len(J),3,3))
    B2=np.array(r['B'][str(b)])%p; B1=np.array(r['B'][str(a)])%p; e1=(c*tr(adj(A1b),np.broadcast_to(B2,A1b.shape)))%p==t['210']%p
    e2=(c*tr(adj(A2b),np.broadcast_to(B1,A2b.shape)))%p==t['120']%p
    e3=True
    ok=e1&e2&e3
    ok_pairs[(a,b)]=set(zip(*[I[np.nonzero(ok)[0]],J[np.nonzero(ok)[1]]]))
    print(' pair',a,b,'solutions',int(ok.sum()))
# arc consistency + backtracking
dom={l:set(cand[l].tolist()) for l in r['L']}
changed=True
while changed:
    changed=False
    for (a,b),S in ok_pairs.items():
        na={x for (x,y) in S if x in dom[a] and y in dom[b]}; nb={y for (x,y) in S if x in dom[a] and y in dom[b]}
        if na!=dom[a] or nb!=dom[b]: dom[a],dom[b]=na,nb; changed=True
print(' after arc consistency',{l:len(v) for l,v in dom.items()})
Ls=r['L']; sols=[]
def bt(i,asg):
    if len(sols)>50: return
    if i==len(Ls): sols.append(dict(asg)); return
    for x in dom[Ls[i]]:
        if all((asg[Ls[j]],x) in ok_pairs[(Ls[j],Ls[i])] for j in range(i)):
            asg[Ls[i]]=x; bt(i+1,asg); del asg[Ls[i]]
bt(0,{})
print(' global solutions',len(sols))
for s in sols[:3]:
    for l in Ls:
        A=AL[s[l]]; B=np.array(r['B'][str(l)])%p
        print('  l',l,'A=',A.tolist(),'A-B=',((A-B)%p).tolist(),'lam',r['lam'][str(l)])
