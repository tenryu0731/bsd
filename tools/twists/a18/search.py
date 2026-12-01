# A223: search (E, chi) with chi of order k in {5,8,10,12} (phi(k)=4), prime conductor q, L(E,chi,1)=0 via modular symbols
import cypari2,sys,time; P=cypari2.Pari(); P.allocatemem(4*10**9)
curves=sys.argv[1]; Q=int(sys.argv[2]); out=open(sys.argv[3],'a')
P('''srch(ai,Q,ks)=my(E=ellinit(ai),N=ellglobalred(E)[1],Mp,xp,Mm,xm,res=List());
 [Mp,xp]=msfromell(E,1);[Mm,xm]=msfromell(E,-1);
 forprime(q=11,Q, if(N%q==0,next);
  my(ks2=[k|k<-ks,(q-1)%k==0]); if(#ks2==0,next);
  my(g=znprimroot(q),vp=vector(q-1),vm=vector(q-1),a=Mod(1,q));
  for(i=0,q-2, my(r=lift(a)); vp[i+1]=mseval(Mp,xp,[r/q,oo]); vm[i+1]=mseval(Mm,xm,[r/q,oo]); a*=g);
  for(j=1,#ks2, my(k=ks2[j], ev=(((q-1)/2)%k==0), v=if(ev,vp,vm), w=vector(k)); 
    for(i=0,q-2, w[i%k+1]+=v[i+1]);
    my(pol=Pol(Vecrev(w))); if(pol%polcyclo(k)==0, listput(res,[N,ai,q,k,ev]))));
 [N,Vec(res)]''')
for line in open(curves):
    ai=line.split()[0]
    t=time.time()
    r=P(f'srch({ai},{Q},[5,8,10,12])')
    out.write(f"# {ai} N={r[0]} {time.time()-t:.0f}s\n")
    for x in r[1]: out.write(str(x)+"\n")
    out.flush()
