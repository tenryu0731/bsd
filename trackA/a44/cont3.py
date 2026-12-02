from pencil import pari, v
co=lambda t:[1,t,1,-1-t,0]; Ps=[[0,0],[1,0]]; p=11; tc=15
def hgiven(t,P,sgn,n=40):
    E=pari.ellinit(co(t)); ch=pari.ellglobalred(E)[1]; Em=pari.ellchangecurve(E,ch)
    Pm=pari.ellchangepoint(P,ch); h=pari.ellpadicheight(Em,p,n,Pm)
    u,r=ch[0],ch[1]
    assert u in (1,-1)
    return h[0]+sgn*r*h[1], h[1], r
for sgn in (1,-1):
    H0=[hgiven(tc,P,sgn) for P in Ps]
    out=[]
    for k in range(1,8):
        H=[hgiven(tc+2*p**k,P,sgn) for P in Ps]
        out.append(min(v(H[i][0]-H0[i][0],p) for i in range(2)))
    print('sgn',sgn,'vΔh0 along k=1..7:',out,' r(tc)=',H0[0][2])
