// Wiedemann kernel vector over GF(p^k) (Zech logs) for B = sum_r c_r T_r - lambda I, T_r given by neighbour tables.
// Input file (binary, little endian int32):  p k  poly[0..k] (monic, primitive)  S  R  then for each r: deg_r c_r(log)  table[S*deg_r]
//   lambda(log)  seed
// Output: S int32 logs (q-1 = zero) of a kernel vector, to stdout file argv[2]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef int32_t i32;
static i32 Q1, ZERO; static i32 *zech; // zech[n] = log(1+g^n), ZERO if 1+g^n=0
static inline i32 fmul(i32 a, i32 b){ if(a==ZERO||b==ZERO) return ZERO; i32 s=a+b; if(s>=Q1) s-=Q1; return s; }
static inline i32 fadd(i32 a, i32 b){ if(a==ZERO) return b; if(b==ZERO) return a; i32 d=b-a; if(d<0) d+=Q1; i32 z=zech[d]; if(z==ZERO) return ZERO; i32 s=a+z; if(s>=Q1) s-=Q1; return s; }
static i32 NEG; // log(-1)
static inline i32 fneg(i32 a){ return a==ZERO?ZERO:fmul(a,NEG); }
static inline i32 fsub(i32 a,i32 b){ return fadd(a,fneg(b)); }
static i32 finv(i32 a){ return a==0?0:Q1-a; }
static i32 S,R,*deg,*cr,*ar,**tab,lam;
static void matvec(const i32*v,i32*out,i32*tmp){
  for(i32 s=0;s<S;s++) out[s]=fmul(fneg(lam),v[s]);
  for(i32 r=0;r<R;r++){ i32 dg=deg[r]; i32*t=tab[r];
    for(i32 s=0;s<S;s++){ i32 acc=ZERO; const i32*row=t+(int64_t)s*dg; for(i32 j=0;j<dg;j++) acc=fadd(acc,v[row[j]]); tmp[s]=acc; }
    for(i32 s=0;s<S;s++) out[s]=fadd(out[s],fmul(cr[r],tmp[s])); }
}
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); i32 p,k; fread(&p,4,1,f); fread(&k,4,1,f); i32*poly=malloc(4*(k+1)); fread(poly,4,k+1,f);
  i32 q=1; for(int i=0;i<k;i++) q*=p; Q1=q-1; ZERO=Q1;
  // build log table: represent element as integer base p (digit i = coeff of x^i)
  i32*lg=malloc(4*q); i32*ex=malloc(4*q); i32*cur=calloc(k,4); cur[0]=1;
  for(i32 n=0;n<Q1;n++){ i32 code=0; for(int i=k-1;i>=0;i--) code=code*p+cur[i]; ex[n]=code; lg[code]=n;
    // multiply by x
    i32 top=cur[k-1]; for(int i=k-1;i>0;i--) cur[i]=cur[i-1]; cur[0]=0;
    for(int i=0;i<k;i++) cur[i]=((cur[i]-top*poly[i])%p+p)%p; }
  lg[0]=ZERO;
  zech=malloc(4*Q1);
  for(i32 n=0;n<Q1;n++){ i32 c=ex[n]; // add 1: digit0 +1
    i32 d0=c%p; i32 c2=c-d0+((d0+1)%p); zech[n]=(c2==0)?ZERO:lg[c2]; }
  { i32 m1=p-1; NEG=lg[m1]; }
  fread(&S,4,1,f); fread(&R,4,1,f); deg=malloc(4*R); cr=malloc(4*R); ar=malloc(4*R); tab=malloc(sizeof(i32*)*R);
  for(i32 r=0;r<R;r++){ fread(&deg[r],4,1,f); fread(&cr[r],4,1,f); fread(&ar[r],4,1,f); tab[r]=malloc((int64_t)4*S*deg[r]); fread(tab[r],4,(int64_t)S*deg[r],f); }
  lam=ZERO; for(i32 r=0;r<R;r++){ i32 a=((ar[r]%p)+p)%p; lam=fadd(lam,fmul(cr[r],lg[a])); }
  i32 seed; fread(&seed,4,1,f); fclose(f); rs^=(uint64_t)seed*2654435761ULL;
  i32 L=2*S+20; i32*seq=malloc(4*L); i32*u=malloc(4*S),*y=malloc(4*S),*v=malloc(4*S),*w=malloc(4*S),*tmp=malloc(4*S);
  for(i32 s=0;s<S;s++){ u[s]=rnd()%Q1; y[s]=rnd()%Q1; }
  memcpy(v,y,4*S);
  for(i32 i=0;i<L;i++){ i32 acc=ZERO; for(i32 s=0;s<S;s++) acc=fadd(acc,fmul(u[s],v[s])); seq[i]=acc; matvec(v,w,tmp); memcpy(v,w,4*S);
    if(i%2000==0){fprintf(stderr,"seq %d/%d\n",i,L);} }
  // Berlekamp-Massey
  i32*C=malloc(4*(L+1)),*Bp=malloc(4*(L+1)),*T=malloc(4*(L+1)); for(i32 i=0;i<=L;i++){C[i]=ZERO;Bp[i]=ZERO;} C[0]=0;Bp[0]=0;
  i32 Ld=0,m=1; i32 b=0;
  for(i32 n=0;n<L;n++){ i32 dd=seq[n]; for(i32 i=1;i<=Ld;i++) dd=fadd(dd,fmul(C[i],seq[n-i]));
    if(dd==ZERO){m++;continue;}
    i32 coef=fmul(dd,finv(b));
    if(2*Ld<=n){ memcpy(T,C,4*(L+1)); for(i32 i=0;i+m<=L;i++) if(Bp[i]!=ZERO) C[i+m]=fsub(C[i+m],fmul(coef,Bp[i])); Ld=n+1-Ld; memcpy(Bp,T,4*(L+1)); b=dd; m=1; }
    else { for(i32 i=0;i+m<=L;i++) if(Bp[i]!=ZERO) C[i+m]=fsub(C[i+m],fmul(coef,Bp[i])); m++; } }
  fprintf(stderr,"BM degree %d\n",Ld);
  // connection poly C(z)=1+c1 z+...; minimal poly f(z)= z^Ld C(1/z) = sum_i C[i] z^(Ld-i). f = z^t g, g(0)!=0: t = number of trailing zero coefs C[Ld],C[Ld-1],...
  i32 t=0; while(t<=Ld && C[Ld-t]==ZERO) t++;
  fprintf(stderr,"t (power of z) %d\n",t);
  if(t==0){ fprintf(stderr,"nonsingular on Krylov space\n"); return 1; }
  // g(z) = sum_{i=0}^{Ld-t} C[i] z^(Ld-t-i); w = g(B) y by Horner
  i32 dg=Ld-t; for(i32 s=0;s<S;s++) w[s]=ZERO;
  for(i32 i=0;i<=dg;i++){ matvec(w,v,tmp); for(i32 s=0;s<S;s++) w[s]=fadd(v[s],fmul(C[i],y[s])); if(i%2000==0) fprintf(stderr,"horner %d/%d\n",i,dg);}
  // now B^t w = 0; find last nonzero
  for(i32 it=0;it<=t+2;it++){ matvec(w,v,tmp); int nz=0; for(i32 s=0;s<S;s++) if(v[s]!=ZERO){nz=1;break;}
    if(!nz){ int wz=0; for(i32 s=0;s<S;s++) if(w[s]!=ZERO){wz=1;break;} if(!wz){fprintf(stderr,"zero vector\n");return 2;}
      FILE*o=fopen(argv[2],"wb"); fwrite(&Q1,4,1,o); fwrite(w,4,S,o); fclose(o); fprintf(stderr,"kernel vector found after %d\n",it); return 0; }
    memcpy(w,v,4*S); }
  fprintf(stderr,"failed\n"); return 3;
}
