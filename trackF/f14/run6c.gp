read("lib.gp"); read("common.gp");
a=[1,1,0,-2582,48720];
P=[[-59, 35], [-58, 116], [-57, 150], [-53, 227], [-40, 320], [-32, 332]];
E0=ellinit(a); print("orig det = ",matdet(ellheightmatrix(E0,P)));
S=shortW(a,P); Es=S[1]; Q=S[2];
print("short det = ",matdet(ellheightmatrix(Es,Q)));
\\ r=6: D=2Ob+P6, base: Ob (k=2), P1..P5, P6, R=2P6-sum P1..5
P6=Q[6]; Rpt=elladd(Es,ellmul(Es,P6,2),ellneg(Es,Q[1])); for(i=2,5,Rpt=elladd(Es,Rpt,ellneg(Es,Q[i])));
print("R = ",Rpt);
emb=emb2OP(Es,P6); C0=emb[1];
Ob=img2OP(emb,Es,[0]); pl=vector(6,i,img2OP(emb,Es,Q[i])); Rp=img2OP(emb,Es,Rpt);
for(i=1,6,if(ev(C0,pl[i])!=0,error("pt off C0")));  if(ev(C0,Rp)!=0,error("R off"));
conds=concat([[Ob,2]],concat(vector(6,i,[pl[i],1]),[[Rp,1]]));
G=pencil(C0,conds); print("G = ",G);
K=kodaira(C0+t*G); print("singular fibres: ",K[1]); print("Sigma(m_v-1) = ",K[2],"  Euler sum = ",K[3], "  => geometric MW rank = ",8-K[2]);
\\ sections: P1..P6 and R (P6 via series since it lies on tangent line at Ob)
lineof(p1,p2)=my(v=[p1[2]*p2[3]-p1[3]*p2[2],p1[3]*p2[1]-p1[1]*p2[3],p1[1]*p2[2]-p1[2]*p2[1]]); v*[X,Y,Z]~;
Ln=lineof(Ob,pl[6]); print("tangent line at O = ",Ln);
rest=ev(C0+t*G, uu*Ob+pl[6]); print("t with tangent line in fibre: ", gcd(vector(4,d,polcoeff(rest,d-1,uu))));
print("t with fibre singular at O: ", gcd(grad(C0+t*G,Ob)));
