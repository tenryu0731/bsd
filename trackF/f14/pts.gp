default(parisize,"512M");
findpts(a,r,B)={my(E=ellinit(a),P=ellratpoints(E,B),S=List(),M);
 for(i=1,#P, my(T=concat(Vec(S),[P[i]])); M=ellheightmatrix(E,T); if(abs(matdet(M))>1e-20, listput(S,P[i])); if(#S==r,break));
 print(a," N=",ellglobalred(E)[1]," found ",#S," det=",matdet(ellheightmatrix(E,Vec(S))));
 Vec(S)};
P6=findpts([1,1,0,-2582,48720],6,200); print(P6);
P7=findpts([0,0,1,-10012,346900],7,500); print(P7);
