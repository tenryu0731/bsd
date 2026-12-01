read("lib.gp"); read("common.gp");
a=[1,1,0,-2582,48720];
P=[[-59, 35], [-58, 116], [-57, 150], [-53, 227], [-40, 320], [-32, 332]];
S=shortW(a,P); Es=S[1]; Q=S[2];
P6=Q[6]; Rpt=elladd(Es,ellmul(Es,P6,2),ellneg(Es,Q[1])); for(i=2,5,Rpt=elladd(Es,Rpt,ellneg(Es,Q[i])));
emb=emb2OP(Es,P6); C0=emb[1];
Ob=img2OP(emb,Es,[0]); pl=vector(6,i,img2OP(emb,Es,Q[i])); Rp=img2OP(emb,Es,Rpt);
conds=concat([[Ob,2]],concat(vector(6,i,[pl[i],1]),[[Rp,1]]));
G=pencil(C0,conds);
\\ sanity: indep test on t=0 (known independent) and on dependent set
print(specialI(C0,G,0,Ob,pl,5));
print(specialI(C0,G,0,Ob,concat(pl,[Rp]),5), "  <- 7 pts, expect rank 6");
for(j=1,6, my(t0=[1,-1,2,1/2,-3,7/5][j]); print(specialI(C0,G,t0,Ob,pl,5)));
