\\ short Weierstrass model and points
shortW(a,pts)={my(E=ellinit(a),Es=ellinit([0,0,0,-27*E.c4,-54*E.c6]),b2=E.b2);
 my(Q=vector(#pts,i,[36*pts[i][1]+3*b2,108*(2*pts[i][2]+a[1]*pts[i][1]+a[3])]));
 for(i=1,#Q,if(!ellisoncurve(Es,Q[i]),error("not on curve")));
 [Es,Q]};
\\ plane model of E: y^2=x^3+a x+b by L(2Ob+P), P=(x6,y6); returns [C0, image map]
emb2OP(Es,P)={my(a=Es.a4,b=Es.a6,x6=P[1],y6=P[2]);
 [Y^2*(X-x6*Z)-2*y6*Y*Z^2-Z*(X^2+x6*X*Z+(x6^2+a)*Z^2), x6, y6]};
img2OP(emb,Es,Q)={my(x6=emb[2],y6=emb[3]);
 if(Q==[0],return([1,0,0])); if(Q[1]==x6, if(Q[2]==y6,return([0,1,0]), return([x6,-(3*x6^2+Es.a4)/(2*y6),1])));
 [Q[1],(Q[2]+y6)/(Q[1]-x6),1]};
\\ specialize: fibre C0+t0*G, Weierstrass via cub2W with origin Ob, map given plane points, height det
special(C0,G,t0,Ob,plist)={my(F=C0+t0*G,W,E,img,H);
 W=cub2W(F,Ob); E=ellinit(W[1]); if(E.disc==0,return(["singular",t0]));
 img=vector(#plist,i,mapPt(W[2],plist[i]));
 for(i=1,#img,if(!ellisoncurve(E,img[i]),error(Str("img not on curve ",i))));
 H=ellheightmatrix(E,img); [t0, ellglobalred(E)[1], matdet(H), matrank(H)]};
\\ independence of points on E/Q (a-invariants Wa) via psi: E(F_p) -> E[ell] in cyclic ell-part case
redpt(Ep,P,p)={if(P==[0],return([0])); my(x=P[1],y=P[2]); if(denominator(x)%p==0,return([0])); [Mod(x,p),Mod(y,p)]};
indep(Wa,pts,ell,pmax)={my(rows=List(),gc=0,np=0);
 forprime(p=5,pmax, my(Ep=iferr(ellinit(Wa,p),e,0)); if(Ep==0||type(Ep)!="t_VEC"||#Ep==0,next);
  my(n=ellcard(Ep)); gc=gcd(gc,n); np++; if(n%ell,next);
  my(cy=ellgroup(Ep)); if(#cy==2 && cy[2]%ell==0, next);
  my(ps=vector(#pts,i,ellmul(Ep,redpt(Ep,pts[i],p),n/ell)),w=0,row=vector(#pts));
  for(i=1,#ps,if(ps[i]!=[0],w=ps[i];break)); if(w==0,next);
  for(i=1,#ps, if(ps[i]==[0],row[i]=0, for(c=1,ell-1,if(ellmul(Ep,w,c)==ps[i],row[i]=c;break))));
  listput(rows,row));
 my(M=matrix(#rows,#pts,i,j,Mod(rows[i][j],ell)));
 [matrank(M), #rows, gc]};
specialI(C0,G,t0,Ob,plist,ell)={my(F=C0+t0*G,W,E,img);
 W=cub2W(F,Ob); E=ellinit(W[1]); if(E.disc==0,return(["singular",t0]));
 img=vector(#plist,i,mapPt(W[2],plist[i]));
 for(i=1,#img,if(!ellisoncurve(E,img[i]),error(Str("img not on curve ",i))));
 my(I=indep(W[1],img,ell,30000)); [t0, "rank mod ell", I[1], "rows",I[2], "gcd#E(Fp)",I[3]]};
