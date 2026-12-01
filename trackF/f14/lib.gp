\\ F-14: rational elliptic surfaces from pencils of plane cubics (H19-2 repair check)
default(realprecision,60);
mon3=[X^3,X^2*Y,X^2*Z,X*Y^2,X*Y*Z,X*Z^2,Y^3,Y^2*Z,Y*Z^2,Z^3];
mon2=[X^2,X*Y,X*Z,Y^2,Y*Z,Z^2];
ev(F,P)=substvec(F,[X,Y,Z],P);
grad(F,P)=[ev(deriv(F,X),P),ev(deriv(F,Y),P),ev(deriv(F,Z),P)];
\\ local analytic parametrization of the plane curve F=0 at smooth point P, precision n (series in s)
localparam(F,P,n)={my(j=0,Q,G,a0,b0,ia,ib,Ga,Gb,a,b,v,w);
 for(i=1,3,if(P[i]!=0,j=i;break)); Q=P/P[j];
 my(idx=setminus([1,2,3],[j])); ia=idx[1]; ib=idx[2];
 v=vector(3); v[j]=1; v[ia]=A_; v[ib]=B_;
 G=ev(F,v); a0=Q[ia]; b0=Q[ib];
 Ga=subst(subst(deriv(G,A_),A_,a0),B_,b0); Gb=subst(subst(deriv(G,B_),A_,a0),B_,b0);
 if(Gb==0, if(Ga==0,error("singular point")); my(tmp=ia);ia=ib;ib=tmp; tmp=a0;a0=b0;b0=tmp; G=subst(subst(subst(G,A_,C_),B_,A_),C_,B_));
 a=a0+s+O(s^n); b=b0+O(s^n);
 for(it=1,n+2, b=b-subst(subst(G,A_,a),B_,b)/subst(subst(deriv(G,B_),A_,a),B_,b));
 w=vector(3); w[j]=1+O(s^n); w[ia]=a; w[ib]=b; w};
\\ conditions: list of [P,k] meaning curve meets C0 at P with multiplicity >= k (along C0)
condrows(C0,conds,mons)={my(M=List());
 for(c=1,#conds, my(P=conds[c][1],k=conds[c][2],par=localparam(C0,P,k+3));
   for(e=0,k-1, listput(M, vector(#mons,m,polcoeff(truncate(ev(mons[m],par)),e,s)))));
 Mat(Vec(M)~)};
\\ pencil: returns second generator G (cubic) of cubics satisfying conds, independent of C0
pencil(C0,conds)={my(M=condrows(C0,conds,mon3),K=matker(M),c0=vector(10,i,polcoeff(polcoeff(polcoeff(C0,[3,2,2,1,1,1,0,0,0,0][i],X),[0,1,0,2,1,0,3,2,1,0][i],Y),[0,0,1,0,1,2,0,1,2,3][i],Z)));
 if(#K!=2, print("  pencil dim = ",#K));
 my(G=0); for(i=1,#K, my(g=K[,i]); if(matrank(Mat([c0~,g]))==2, G=sum(m=1,10,g[m]*mon3[m]); break)); G};
\\ third intersection of tangent at Ob with cubic F
thirdpt(F,Ob)={my(g=grad(F,Ob),D,al,be,Kg=matker(Mat(g)));
 D=Kg[,1]~; if(matrank(Mat([Ob~,D~]))<2, D=Kg[,2]~);
 my(pu=ev(F,[U_*Ob[1]+V_*D[1],U_*Ob[2]+V_*D[2],U_*Ob[3]+V_*D[3]]));
 al=polcoeff(polcoeff(pu,1,U_),2,V_); be=polcoeff(polcoeff(pu,0,U_),3,V_);
 be*Ob-al*D};
\\ Weierstrass model of smooth plane cubic F with rational point Ob; returns [E, map data]
cub2W(F,Ob)={my(lT,Ob1,flex,m,Q,g,K,c,cond,Wa,A,B,lam);
 lT=grad(F,Ob)*[X,Y,Z]~; Ob1=thirdpt(F,Ob); flex=(matrank(Mat([Ob~,Ob1~]))<2);
 Q=[1,0,0]; foreach([[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,2,3]],q, if(ev(lT,q)!=0 && matrank(Mat([Ob1~,q~]))==2, Q=q; break));
 my(mv=[Ob1[2]*Q[3]-Ob1[3]*Q[2],Ob1[3]*Q[1]-Ob1[1]*Q[3],Ob1[1]*Q[2]-Ob1[2]*Q[1]]); m=mv*[X,Y,Z]~;
 cond=if(flex,[[Ob,3]],[[Ob,1],[Ob1,2]]);
 K=matker(condrows(F,cond,mon2));
 \\ choose g not in span(lT^2, lT*m)
 my(sp=[lT^2,lT*m], cv(p)=vector(6,i,polcoeff(polcoeff(polcoeff(p,[2,1,1,0,0,0][i],X),[0,1,0,2,1,0][i],Y),[0,0,1,0,1,2][i],Z)));
 g=0; for(i=1,#K, my(gg=sum(j=1,6,K[j,i]*mon2[j])); if(matrank(Mat([cv(sp[1])~,cv(sp[2])~,cv(gg)~]))==3, g=gg;break));
 if(g==0,error("no g"));
 \\ relation sum c_i Q_i = F*(aX+bY+cZ)
 my(Qs=[g^2,m*g*lT,g*lT^2,m^3*lT,m^2*lT^2,m*lT^3,lT^4,-F*X,-F*Y,-F*Z], mon4=List());
 for(i=0,4,for(j=0,4-i,listput(mon4,[i,j,4-i-j])));
 my(Mr=matrix(#mon4,10,a,b, polcoeff(polcoeff(polcoeff(Qs[b],mon4[a][1],X),mon4[a][2],Y),mon4[a][3],Z)));
 K=matker(Mr); if(#K!=1,error(Str("relation dim ",#K))); c=K[,1];
 A=c[1]; B=-c[4]; if(A==0||B==0,error("degenerate"));
 Wa=[c[2]/A, -c[5]/A, c[3]*B/A^2, -c[6]*B/A^2, -c[7]*B^2/A^3];
 [Wa,[lT,m,g,B/A,F,Ob]]};
mapPt(md,P)={my(lT=md[1],m=md[2],g=md[3],sc=md[4],F=md[5],Ob=md[6],x,y);
 if(matrank(Mat([Ob~,P~]))<2, return([0]));
 if(ev(lT,P)!=0, x=ev(m,P)/ev(lT,P); y=ev(g,P)/ev(lT,P)^2,
   my(par=localparam(F,P,8)); x=ev(m,par)/ev(lT,par); y=ev(g,par)/ev(lT,par)^2;
   if(valuation(x,s)<0||valuation(y,s)<0,error("pole at P")); x=polcoeff(x,0,s); y=polcoeff(y,0,s));
 [x*sc,y*sc]};
\\ Kodaira types of the generic fibre over Q(t), from the Jacobian via ellfromeqn
kodtyp(v4,v6,vd)={my(e=min(min(v4\4,v6\6),vd\12)); v4-=4*e; v6-=6*e; vd-=12*e;
 if(vd==0,return(["I0",1,0])); if(v4==0,return([Str("I",vd),vd,vd]));
 if(vd==2,return(["II",1,2])); if(vd==3,return(["III",2,3])); if(vd==4,return(["IV",3,4])); if(vd==6,return(["I0*",5,6]));
 if(vd>6&&v4==2,return([Str("I",vd-6,"*"),vd-1,vd]));
 if(vd==8,return(["IV*",7,8])); if(vd==9,return(["III*",8,9])); if(vd==10,return(["II*",9,10])); ["?",v4,v6,vd]};
kodaira(F)={my(a=ellfromeqn(ev(F,[x,y,1])),b2,b4,b6,b8,c4,c6,D,fac,res=List(),tot=0,eul=0,pl);
 b2=a[1]^2+4*a[2]; b4=2*a[4]+a[1]*a[3]; b6=a[3]^2+4*a[5];
 b8=a[1]^2*a[5]+4*a[2]*a[5]-a[1]*a[3]*a[4]+a[2]*a[3]^2-a[4]^2;
 c4=b2^2-24*b4; c6=-b2^3+36*b2*b4-216*b6; D=-b2^2*b8-8*b4^3-27*b6^2+9*b2*b4*b6;
 my(L=concat([factor(numerator(D))[,1], factor(denominator(D))[,1], if(c4!=0,factor(numerator(c4))[,1],[]~), if(c4!=0,factor(denominator(c4))[,1],[]~), if(c6!=0,factor(numerator(c6))[,1],[]~),if(c6!=0,factor(denominator(c6))[,1],[]~)]));
 L=Set([p | p<-L, poldegree(p,t)>0]);
 my(vv(f,p)=if(f==0,10^6,valuation(numerator(f),p)-valuation(denominator(f),p)),
    vinf(f)=if(f==0,10^6,poldegree(denominator(f),t)-poldegree(numerator(f),t)));
 for(i=1,#L, my(p=L[i],T=kodtyp(vv(c4,p),vv(c6,p),vv(D,p)),d=poldegree(p,t));
   if(T[1]!="I0", listput(res,[p,T[1]]); tot+=d*(T[2]-1); eul+=d*T[3]));
 my(Ti=kodtyp(vinf(c4),vinf(c6),vinf(D))); if(Ti[1]!="I0",listput(res,["inf",Ti[1]]); tot+=Ti[2]-1; eul+=Ti[3]);
 [Vec(res), tot, eul]};
