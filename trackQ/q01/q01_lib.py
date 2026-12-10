# Q-01 helpers: unit-root parameter u (Katz E2 = -12u up to a unit) and Kaneko-Zagier Z_p
import cypari2
P = cypari2.Pari(); P.allocatemem(2*10**9)

P('uroot(E,p,n)=my(F=ellpadicfrobenius(E,p,n),ap=ellap(E,p),al=polrootspadic(x^2-ap*x+p,p,n));'
  'al=if(valuation(al[1],p)==0,al[1],al[2]);my(M=F-al*matid(2));'
  'if(valuation(M[1,1],p)==0,-M[1,2]/M[1,1],if(valuation(M[2,1],p)==0,-M[2,2]/M[2,1],error("pivot")))')
# Z_p over F_p (Sebbar-Besrour (3.6)); S_p from the Hasse invariant of the j-family
P('ssj(p)=my(m=(p-1)/2,H=sum(k=0,m,binomial(m,k)^2*y^k)*Mod(1,p),'
  'R=polresultant(H,j*y^2*(y-1)^2-256*(y^2-y+1)^3,y),S=R/gcd(R,deriv(R,j)));S=S/pollead(S);'
  '[S,(p%3==2),(p%4==3)]')
P('Zp(p)=my(t=ssj(p),S=t[1],d=t[2],e=t[3]);my(Z=-12*deriv(S,j)+if(d,8*S/j,0)+if(e,6*S/(j-1728),0));'
  'if(poldegree(S)!=p\\12+d+e,error("degS"));Z')
def famE(jv):
    # y^2 = x^3 + 3j(1728-j)x + 2j(1728-j)^2 , j(E)=j
    return P.ellinit([0,0,0,P('3*(%s)*(1728-(%s))'%(jv,jv)),P('2*(%s)*(1728-(%s))^2'%(jv,jv))])
def shortE(ainv):
    E=P.ellinit(ainv); c4,c6=E[9],E[10]
    return P.ellinit([0,0,0,-27*c4,-54*c6]), E
