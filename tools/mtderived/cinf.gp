\\ Omega_ms calibration via quadratic twist, and C_inf = L^{(r)}(1)/r! /(Omega_ms * Reg)
oms(ai)={my(E=ellinit(ai),M,xp,N=ellglobalred(E)[1]); [M,xp]=msfromell(E,1);
 forprime(d=5,500, if(d%4!=1||N%d==0,next); my(S=sum(a=1,d-1,kronecker(a,d)*(-mseval(M,xp,[a/d,oo])))); if(S==0,next);
   my(Lt=lfun(ellinit(elltwist(E,d)),1)); return(Lt*sqrt(d)/S)); 0}
cinf(ai,Ps)={my(E=ellinit(ai),r=#Ps,Om=oms(ai),Lr=ellL1(E,r)/r!); \\ L^{(r)}/r!
 my(Reg=matdet(ellheightmatrix(E,Ps))); [Om, E.omega[1], Lr/(Om*Reg)]}
