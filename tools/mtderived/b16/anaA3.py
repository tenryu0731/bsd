# analyse phase A outputs: compare theta coefficients (mod p) with c*(-1)^c * M^{abc}, M = coeffs of det(x1 B1 + x2 B2 + y H)
import sys, json, glob, cypari2
from collections import Counter
P=cypari2.Pari()
def detpoly(B1,B2,H,p):
    m=P.matrix(3,3,[f'Mod({B1[i][j]},{p})*x1+Mod({B2[i][j]},{p})*x2+Mod({H[i][j]},{p})*y' for i in range(3) for j in range(3)])
    d=P.matdet(m); out={}
    for a in range(4):
        for b in range(4-a):
            c=3-a-b; t=P.polcoef(P.polcoef(P.polcoef(d,a,'x1'),b,'x2'),c,'y'); out[f'{a}{b}{c}']=int(P.lift(t)) if t!=0 else 0
    return out
def ratio(t,m,p):
    if m%p: return t*pow(m,-1,p)%p
    return 'z' if t%p==0 else 'Z!'
tot=Counter()
for f in sorted(glob.glob(sys.argv[1] if len(sys.argv)>1 else 'out/A.*.json')):
    try: r=json.load(open(f))
    except Exception: continue
    p=r['p']; H=[[x%p for x in row] for row in r['H']]; Z=[[0]*3 for _ in range(3)]
    low=[k for k in r['theta_p3'] if sum(map(int,k))<=2]
    D0=detpoly(Z,Z,H,p); y3=r['theta_p3']['003']%p
    c_from_y3 = ratio(y3*(p-1)%p, D0['003'], p)  # [y3] = -c det H
    lines=[f"{r['lab']} p={p} detH={D0['003']} [y3]={y3} c(y3)={c_from_y3} lowp3={[r['theta_p3'][k]%p for k in low]}"]
    badQ0=0; q1=Counter(); rat=Counter(); rat102=Counter()
    for key,t in r['pair'].items():
        a,b=key.split(','); B1=r['B'][a]; B2=r['B'][b]
        M=detpoly(B1,B2,H,p)
        for k,v in t.items():
            d=sum(map(int,k))
            if d<=2 and v%p: badQ0+=1
            if d==3 and (k[0] in '23' or k[1] in '23'):
                q1['0' if v%p==0 else 'nz']+=1
        sgn=lambda k: (-1)**int(k[2])
        rat[ratio(sgn('111')*t['111'],M['111'],p)]+=1
        for k in ['102','012']: rat102[ratio(sgn(k)*t[k],M[k],p)]+=1
    sing=Counter()
    for l,t in r['single'].items():
        B1=r['B'][l]; M=detpoly(B1,Z,H,p)
        for k in ['102']: sing[ratio(t[k],M[k],p)]+=1
        for k in ['201','300']: sing['x1^2:'+('0' if t[k]%p==0 else 'nz')]+=1
        for k,v in t.items():
            if sum(map(int,k))<=2 and v%p: sing['lowNZ']+=1
    lines.append(f"  pairs={len(r['pair'])} Q0bad={badQ0} Q1={dict(q1)} Q2 ratio(-[x1x2y]/M111)={dict(rat)} ratio([x_iy2]/M)={dict(rat102)} single={dict(sing)}")
    print('\n'.join(lines))
