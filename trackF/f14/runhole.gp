read("lib.gp"); read("common.gp");
\\ illustrate the hole in H-19's generic pencil: rank-6 curve, 9 distinct base points (no infinitely near), flex embedding
a=[1,1,0,-2582,48720];
P=[[-59, 35], [-58, 116], [-57, 150], [-53, 227], [-40, 320], [-32, 332]];
S=shortW(a,P); Es=S[1]; Q=S[2];
C0=Y^2*Z-X^3-Es.a4*X*Z^2-Es.a6*Z^3; Ob=[0,1,0];
P7=elladd(Es,Q[1],Q[2]); P8=elladd(Es,Q[3],ellneg(Es,Q[4]));
pts=concat(Q,[P7]); Rpt=[0]; for(i=1,7,Rpt=elladd(Es,Rpt,pts[i])); Rpt=ellneg(Es,Rpt);
pl=vector(7,i,[pts[i][1],pts[i][2],1]); Rp=[Rpt[1],Rpt[2],1];
\\ base: O, P1..P7, R  (9 points; sum zero)
conds=concat([[Ob,1]],concat(vector(7,i,[pl[i],1]),[[Rp,1]]));
G=pencil(C0,conds);
Kd=kodaira(C0+t*G);
print("hole demo: fibres ",[[if(type(z[1])=="t_POL",poldegree(z[1]),z[1]),z[2]] | z<-Kd[1]], "  Sigma=",Kd[2]," Euler=",Kd[3]," geometric rank=",8-Kd[2]);
for(j=1,3, my(t0=[0,1,-1][j]); print("   ",specialI(C0,G,t0,Ob,pl,5)));
