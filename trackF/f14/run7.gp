read("lib.gp"); read("common.gp");
\\ build E with >= 8 rational points: plane cubic through 8 chosen points
setrand(14);
{for(trial=1,50,
pts8=vector(8,i,[random(21)-10,random(21)-10,1]);
if(#Set(pts8)<8,next);
my(bad=0); for(i=1,8,for(j=i+1,8,for(k=j+1,8, if(matdet(Mat([pts8[i]~,pts8[j]~,pts8[k]~]))==0,bad=1)))); if(bad,next);
K=matker(Mat(vector(8,i,vector(10,m,ev(mon3[m],pts8[i])))~)); if(#K!=2,next);
C=sum(m=1,10,(K[m,1]+K[m,2])*mon3[m]);
my(Wt=iferr(cub2W(C,pts8[1]),e,0)); if(Wt==0,next); W=Wt;
E=ellinit(W[1]); if(E==[],next);
img=vector(7,i,mapPt(W[2],pts8[i+1]));
my(I=indep(W[1],img,5,20000)); print("trial ",trial," mod-5 rank ",I[1]);
if(I[1]==7,break));}
Em=ellminimalmodel(E,&ch); img=ellchangepoint(img,ch);
print("pts8 = ",pts8);
print("E = ",Em[1..5]);
S=shortW(Em[1..5],img); Es=S[1]; Q=S[2];
\\ r=7: D=2O+T, T=P1+P2+P3; base: O (k=1), P1..P7, R=3T - sum P_i
T=elladd(Es,elladd(Es,Q[1],Q[2]),Q[3]);
Rpt=ellmul(Es,T,3); for(i=1,7,Rpt=elladd(Es,Rpt,ellneg(Es,Q[i])));
emb=emb2OP(Es,T); C0=emb[1];
Ob=img2OP(emb,Es,[0]); pl=vector(7,i,img2OP(emb,Es,Q[i])); Rp=img2OP(emb,Es,Rpt);
for(i=1,7,if(ev(C0,pl[i])!=0,error("pt off C0"))); if(ev(C0,Rp)!=0,error("R off"));
print("P1P2P3 collinear: ", matdet(Mat([pl[1]~,pl[2]~,pl[3]~]))==0);
conds=concat([[Ob,1]],concat(vector(7,i,[pl[i],1]),[[Rp,1]]));
G=pencil(C0,conds);
Kd=kodaira(C0+t*G); print("singular fibres: ",apply(z->[if(type(z[1])=="t_POL",poldegree(z[1]),z[1]),z[2]],Kd[1]));
print("Sigma(m_v-1) = ",Kd[2],"  Euler sum = ",Kd[3], "  => geometric MW rank = ",8-Kd[2]);
\\ which fibre contains the line P1P2P3? line L; member C0+t*G restricted: find t with L | C0+tG
for(j=1,7, my(t0=[0,1,-1,2,1/2,-3,7/5][j]); print(specialI(C0,G,t0,Ob,pl,5)));
print("t=0 with R (8 pts): ", specialI(C0,G,0,Ob,concat(pl,[Rp]),5));
\\ fibre containing the line P1P2P3
lineof(p1,p2)=my(v=[p1[2]*p2[3]-p1[3]*p2[2],p1[3]*p2[1]-p1[1]*p2[3],p1[1]*p2[2]-p1[2]*p2[1]]); v*[X,Y,Z]~;
Ln=lineof(pl[1],pl[2]); print("line = ",Ln, " through P3: ",ev(Ln,pl[3])==0);
\\ parametrize line: two points on it
q1=pl[1]; q2=pl[2]; rest=subst(ev(C0+t*G, uu*q1+q2),uu,uu); print("t with line in fibre: ", gcd(vector(4,d,polcoeff(rest,d-1,uu))));
print("t with fibre singular at O: ", gcd(grad(C0+t*G,Ob)));
