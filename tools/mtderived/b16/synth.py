# synthetic data from model H_A to validate csp.py
import json, random, itertools, cypari2
P=cypari2.Pari(); p=5; random.seed(1)
def rs(): 
    a=[[0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(i,3): a[i][j]=a[j][i]=random.randrange(p)
    return a
H=rs(); c=3; L=[11,31,41,61,71]; A={l:rs() for l in L}
def poly(mats):  # det(sum v_i M_i - y H) coefficients as dict over monomials in (x1,x2,y)
    vs=['x1','x2']; s=f'matdet(' + '+'.join(f'{v}*Mat({M})' for v,M in zip(vs,mats)) + f'-y*Mat({H}))'
    return P(s.replace('[[','[').replace(']]',']').replace('], [','; '))
def coef(d,a,b,cc): return int(P.lift(P.Mod(P.polcoef(P.polcoef(P.polcoef(d,a,'x1'),b,'x2'),cc,'y'),p)))
def full(d):
    return {f'{a}{b}{cc}':0 for a in range(4) for b in range(4) for cc in range(4) if a+b+cc<=3}
r={'lab':'synth','p':p,'H':H,'L':L,'B':{str(l):A[l] for l in L},'lam':{}}
d0=P(f'matdet(-y*Mat({H}))'.replace('[[','[').replace(']]',']').replace('], [','; '))
t=full(None); t['003']=c*coef(d0,0,0,3)%p; r['theta_p3']=t
r['single']={}
for l in L:
    d=poly([A[l]]); t=full(None)
    for k in ['300','201','102']: t[k]=c*coef(d,int(k[0]),0,int(k[2]))%p
    r['single'][str(l)]=t
r['pair']={}
for a,b in itertools.combinations(L,2):
    d=poly([A[a],A[b]]); t=full(None)
    for k in ['210','120','111']: t[k]=c*coef(d,int(k[0]),int(k[1]),int(k[2]))%p
    r['pair'][f'{a},{b}']=t
json.dump(r,open('out/synth.json','w'))
print('A',A)
