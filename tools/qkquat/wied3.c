// D-02: wied2.c + optional augmented column (mode 1) for Hensel lifting.
// mode 0: kernel vector of A = sum_r c_r (T_r - a_r) (as wied2).
// mode 1: solve A h = -e (e = sum_r c_r e_r, e_r in F_5^S given), h normalised by h[s0]=0 where g[s0]!=0; output F_5 codes.
// Build: gcc -O3 -fopenmp -o wied3 wied3.c
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef int32_t i32; typedef uint64_t u64;
static int P, K; static i32 Q, Q1, ZERO; static i32 *lg, *ex, *zech; static u64 *c2p; static u64 M3, M1;
static u64 *code2pk;            // base-p code -> packed
static i32 chunkcode[4][4096];  // packed chunk (3 digits, 12 bits) -> partial base-p code
static inline u64 red(u64 s){ u64 t=s+M3; u64 ge=(t>>3)&M1; return s-ge*5; }   // digits in [0,9] -> [0,4]  (p=5 only)
static inline u64 padd(u64 a,u64 b){ return red(a+b); }
static inline i32 pk2code(u64 a){ i32 c=0; for(int j=0;j*3<K;j++) c+=chunkcode[j][(a>>(12*j))&0xfff]; return c; }
static inline i32 flog(u64 a){ return lg[pk2code(a)]; }
static inline u64 fexp(i32 l){ return l==ZERO?0:code2pk[ex[l]]; }
static inline i32 lmul(i32 a,i32 b){ if(a==ZERO||b==ZERO) return ZERO; i32 s=a+b; if(s>=Q1) s-=Q1; return s; }
static inline u64 gmul(u64 a,u64 b){ return fexp(lmul(flog(a),flog(b))); }
typedef struct { u64 t[4][4096]; } ctab;
static void mkctab(ctab*T,i32 lc){ // table for multiplication by constant with log lc
  for(int j=0;j*3<K;j++) for(int e=0;e<4096;e++){ u64 a=((u64)e)<<(12*j); int ok=1; for(int d=0;d<3;d++) if(((e>>(4*d))&15)>=P) ok=0;
      T->t[j][e]= ok? fexp(lmul(flog(a),lc)) : 0; } }
static inline u64 cmul(const ctab*T,u64 a){ u64 r=0; for(int j=0;j*3<K;j++) r=padd(r,T->t[j][(a>>(12*j))&0xfff]); return r; }
static i32 S,R,D,MODE,*ecomb,*gv,*rrow; static i32 S0,R0_,*deg,*cr,*ar,**tab; static ctab *CT; static ctab CL; // CL: multiply by -lambda
static inline i32 ladd(i32 a,i32 b);
static void matvec(const u64*v,u64*out){
  #pragma omp parallel for schedule(static)
  for(i32 s=0;s<S;s++){ u64 o=cmul(&CL,v[s]);
    for(i32 r=0;r<R;r++){ i32 dg=deg[r]; const i32*row=tab[r]+(int64_t)s*dg; u64 acc=0; for(i32 j=0;j<dg;j++) acc=padd(acc,v[row[j]]); o=padd(o,cmul(&CT[r],acc)); }
    if(MODE==1){ i32 l=flog(v[S]); if(l!=ZERO) o=padd(o,fexp(lmul(ecomb[s],l))); }
    out[s]=o; }
  if(MODE==1){ i32 acc=ZERO; for(i32 s=0;s<=S;s++){ i32 l=flog(v[s]); if(l!=ZERO) acc=ladd(acc,lmul(rrow[s],l)); } out[S]= acc==ZERO?0:fexp(acc); }
}
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline i32 ladd(i32 a,i32 b){ if(a==ZERO) return b; if(b==ZERO) return a; i32 d=b-a; if(d<0) d+=Q1; i32 z=zech[d]; if(z==ZERO) return ZERO; i32 s=a+z; if(s>=Q1) s-=Q1; return s; }
static i32 NEG;
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); if(fread(&P,4,1,f)!=1) return 9; if(fread(&K,4,1,f)!=1) return 9; i32*poly=malloc(4*(K+1)); if(fread(poly,4,K+1,f)!=(size_t)(K+1)) return 9;
  if(P!=5||K>12){fprintf(stderr,"p must be 5, k<=12\n");return 9;}
  Q=1; for(int i=0;i<K;i++) Q*=P; Q1=Q-1; ZERO=Q1; M3=0; M1=0; for(int i=0;i<K;i++){ M3|=(u64)3<<(4*i); M1|=(u64)1<<(4*i); }
  lg=malloc(4*(size_t)Q); ex=malloc(4*(size_t)Q); i32*cur=calloc(K,4); cur[0]=1;
  for(i32 n=0;n<Q1;n++){ i32 code=0; for(int i=K-1;i>=0;i--) code=code*P+cur[i]; ex[n]=code; lg[code]=n;
    i32 top=cur[K-1]; for(int i=K-1;i>0;i--) cur[i]=cur[i-1]; cur[0]=0; for(int i=0;i<K;i++) cur[i]=((cur[i]-top*poly[i])%P+P)%P; }
  lg[0]=ZERO; ex[ZERO]=0;
  zech=malloc(4*(size_t)Q1); for(i32 n=0;n<Q1;n++){ i32 c=ex[n]; i32 d0=c%P; i32 c2=c-d0+((d0+1)%P); zech[n]=(c2==0)?ZERO:lg[c2]; }
  NEG=lg[P-1];
  code2pk=malloc(8*(size_t)Q); for(i32 c=0;c<Q;c++){ u64 a=0; i32 x=c; for(int i=0;i<K;i++){ a|=(u64)(x%P)<<(4*i); x/=P; } code2pk[c]=a; }
  for(int j=0;j<4;j++) for(int e=0;e<4096;e++){ i32 c=0,pw=1; for(int i=0;i<3*j;i++) pw*=P; for(int d=0;d<3;d++){ int dig=(e>>(4*d))&15; if(3*j+d<K) c+=dig*pw; pw*=P; } chunkcode[j][e]=c; }
  if(fread(&S,4,1,f)!=1) return 9; if(fread(&R,4,1,f)!=1) return 9; deg=malloc(4*R); cr=malloc(4*R); ar=malloc(4*R); tab=malloc(sizeof(i32*)*R); CT=malloc(sizeof(ctab)*R);
  for(i32 r=0;r<R;r++){ if(fread(&deg[r],4,1,f)!=1||fread(&cr[r],4,1,f)!=1||fread(&ar[r],4,1,f)!=1) return 9; tab[r]=malloc((int64_t)4*S*deg[r]); if(fread(tab[r],4,(int64_t)S*deg[r],f)!=(size_t)S*deg[r]) return 9; mkctab(&CT[r],cr[r]); }
  i32 lam=ZERO; for(i32 r=0;r<R;r++){ i32 a=((ar[r]%P)+P)%P; lam=ladd(lam,lmul(cr[r],lg[a])); }
  mkctab(&CL, lmul(lam,NEG));
  i32 seed; if(fread(&seed,4,1,f)!=1) return 9;
  MODE=0; if(fread(&MODE,4,1,f)!=1) MODE=0;
  D=S;
  if(MODE==1){ D=S+1; ecomb=malloc(4*S); gv=malloc(4*S); for(i32 s=0;s<S;s++) ecomb[s]=ZERO;
    i32*tmp=malloc(4*S);
    for(i32 r=0;r<R;r++){ if(fread(tmp,4,S,f)!=(size_t)S) return 9; for(i32 s=0;s<S;s++){ i32 e=((tmp[s]%P)+P)%P; if(e) ecomb[s]=ladd(ecomb[s],lmul(cr[r],lg[e])); } }
    if(fread(tmp,4,S,f)!=(size_t)S) return 9; for(i32 s=0;s<S;s++) gv[s]=((tmp[s]%P)+P)%P;
    rrow=malloc(4*(S+1)); for(i32 s=0;s<=S;s++) rrow[s]=rnd()%Q1; }  // random last row: kernel becomes 1-dim with t != 0
  fclose(f); rs^=(uint64_t)seed*2654435761ULL;
  fprintf(stderr,"S=%d R=%d threads=%d\n",S,R,omp_get_max_threads());
  i32 L=2*D+20; i32*seq=malloc(4*L); unsigned char*u=malloc(D); u64*y=malloc(8*D),*v=malloc(8*D),*w=malloc(8*D);
  i32 ucl[256]; for(int m=0;m<256;m++) ucl[m]=rnd()%Q1;   // u = sum_m ucl[m]*1_{A_m}, random partition
  for(i32 s=0;s<D;s++){ u[s]=rnd()%256; y[s]=code2pk[rnd()%Q]; }
  memcpy(v,y,8*D);
  // checkpointing (argv[3]): phase 1 = sequence, 2 = Berlekamp-Massey, 3 = Horner
  const char*ck= argc>3? argv[3] : NULL; i32 ph=0, pi=0; i32 hdr[3]={S,MODE,seed};
  i32*C=malloc(4*(L+1)),*Bp=malloc(4*(L+1)),*T=malloc(4*(L+1)); for(i32 i=0;i<=L;i++){C[i]=ZERO;Bp[i]=ZERO;} C[0]=0;Bp[0]=0;
  i32 Ld=0,m=1,lenB=1,lenC=1; i32 b=0;
  if(ck){ FILE*cf=fopen(ck,"rb"); if(cf){ i32 h2[3]; if(fread(h2,4,3,cf)==3 && h2[0]==S && h2[1]==MODE && h2[2]==seed && fread(&ph,4,1,cf)==1 && fread(&pi,4,1,cf)==1){
        int ok=1;
        if(ph>=1) ok&= fread(seq,4,L,cf)==(size_t)L;
        if(ph==1) ok&= fread(v,8,D,cf)==(size_t)D;
        if(ph>=2){ i32 st[6]; ok&= fread(st,4,6,cf)==6; Ld=st[0];m=st[1];lenB=st[2];lenC=st[3];b=st[4]; ok&= fread(C,4,L+1,cf)==(size_t)(L+1); ok&= fread(Bp,4,L+1,cf)==(size_t)(L+1); }
        if(ph==3) ok&= fread(w,8,D,cf)==(size_t)D;
        if(!ok){ ph=0; pi=0; memcpy(v,y,8*D); Ld=0;m=1;lenB=1;lenC=1;b=0; for(i32 i=0;i<=L;i++){C[i]=ZERO;Bp[i]=ZERO;} C[0]=0;Bp[0]=0; }
        else fprintf(stderr,"resume phase %d at %d\n",ph,pi); } else { ph=0; pi=0; } fclose(cf); } }
  #define SAVE(PH,PI) do{ if(ck){ char tmpn[512]; snprintf(tmpn,512,"%s.tmp",ck); FILE*cf=fopen(tmpn,"wb"); i32 a_=PH,b_=PI; fwrite(hdr,4,3,cf); fwrite(&a_,4,1,cf); fwrite(&b_,4,1,cf); \
      fwrite(seq,4,L,cf); if(a_==1) fwrite(v,8,D,cf); if(a_>=2){ i32 st[6]={Ld,m,lenB,lenC,b,0}; fwrite(st,4,6,cf); fwrite(C,4,L+1,cf); fwrite(Bp,4,L+1,cf);} if(a_==3) fwrite(w,8,D,cf); fclose(cf); rename(tmpn,ck);} }while(0)
  i32 i0 = (ph==1)? pi : (ph>=2? L : 0);
  for(i32 i=i0;i<L;i++){ if(ck && i>i0 && i%10000==0) SAVE(1,i); u64 acc[256]; memset(acc,0,sizeof acc); for(i32 s=0;s<D;s++) acc[u[s]]=padd(acc[u[s]],v[s]);
    i32 tot=ZERO; for(int m=0;m<256;m++) tot=ladd(tot,lmul(ucl[m],flog(acc[m])));
    seq[i]=tot; matvec(v,w); u64*tm=v; v=w; w=tm;
    if(i%5000==0){fprintf(stderr,"seq %d/%d %.1fs\n",i,L,omp_get_wtime());} }
  // Berlekamp-Massey in log form
  i32 n0 = (ph==2)? pi : (ph==3? L : 0);
  for(i32 n=n0;n<L;n++){ if(ck && n>n0 && n%10000==0) SAVE(2,n); i32 dd=seq[n]; for(i32 i=1;i<=Ld;i++) dd=ladd(dd,lmul(C[i],seq[n-i]));
    if(dd==ZERO){m++;continue;}
    i32 coef=lmul(lmul(dd,b==0?0:Q1-b),NEG);
    if(2*Ld<=n){ memcpy(T,C,4*(L+1)); int lt=lenC;
      for(i32 i=0;i<lenB && i+m<=L;i++) if(Bp[i]!=ZERO) C[i+m]=ladd(C[i+m],lmul(coef,Bp[i]));
      if(lenB+m>lenC) lenC=lenB+m; Ld=n+1-Ld; memcpy(Bp,T,4*(L+1)); lenB=lt; b=dd; m=1; }
    else { for(i32 i=0;i<lenB && i+m<=L;i++) if(Bp[i]!=ZERO) C[i+m]=ladd(C[i+m],lmul(coef,Bp[i])); if(lenB+m>lenC) lenC=lenB+m; m++; }
    if(n%20000==0) fprintf(stderr,"BM %d/%d L=%d\n",n,L,Ld); }
  fprintf(stderr,"BM degree %d\n",Ld);
  i32 t=0; while(t<=Ld && C[Ld-t]==ZERO) t++;
  fprintf(stderr,"t %d\n",t); if(t==0){ fprintf(stderr,"nonsingular\n"); return 1; }
  i32 dg=Ld-t; i32 h0_=0; if(ph==3) h0_=pi; else for(i32 s=0;s<D;s++) w[s]=0;
  i32*ylog=malloc(4*D); for(i32 s=0;s<D;s++) ylog[s]=flog(y[s]);
  for(i32 i=h0_;i<=dg;i++){ if(ck && i>h0_ && i%5000==0) SAVE(3,i); matvec(w,v); i32 ci=C[i];
    #pragma omp parallel for schedule(static)
    for(i32 s=0;s<D;s++) w[s]=padd(v[s],fexp(lmul(ci,ylog[s])));
    if(i%5000==0) fprintf(stderr,"horner %d/%d\n",i,dg); }
  for(i32 it=0;it<=t+2;it++){ matvec(w,v); int nz=0; for(i32 s=0;s<D;s++) if(v[s]){nz=1;break;}
    if(!nz){ int wz=0; for(i32 s=0;s<D;s++) if(w[s]){wz=1;break;} if(!wz){fprintf(stderr,"zero vector\n");return 2;}
      FILE*o=fopen(argv[2],"wb");
      if(MODE==0){ i32*outv=malloc(4*S); for(i32 s=0;s<S;s++) outv[s]=flog(w[s]); fwrite(&Q1,4,1,o); fwrite(outv,4,S,o); }
      else {
        i32 lb=flog(w[S]); if(lb==ZERO){ fprintf(stderr,"last coordinate zero (homogeneous kernel vector)\n"); fclose(o); return 4; }
        i32 ninv=(Q1-lb)%Q1; i32 s0=-1; for(i32 s=0;s<S;s++) if(gv[s]){s0=s;break;}
        i32 x0=lmul(flog(w[s0]),ninv); i32 gam=lmul(x0,(Q1-lg[gv[s0]])%Q1);  // gamma = x[s0]/g[s0]
        i32*outv=malloc(4*S); i32 bad=0;
        for(i32 s=0;s<S;s++){ i32 xs=lmul(flog(w[s]),ninv); i32 gs= gv[s]? lmul(gam,lg[gv[s]]) : ZERO;
          i32 hs=ladd(xs, gs==ZERO?ZERO:lmul(gs,NEG)); i32 code= hs==ZERO?0:ex[hs]; if(code>=P) bad++; outv[s]=code; }
        i32 m1=-1; fwrite(&m1,4,1,o); fwrite(outv,4,S,o);
        fprintf(stderr,"lift: non-F_p entries %d\n",bad); if(bad){ fclose(o); return 5; } }
      fclose(o); if(ck) remove(ck); fprintf(stderr,"kernel vector found after %d\n",it); return 0; }
    u64*tm=w; w=v; v=tm; }
  fprintf(stderr,"failed\n"); return 3;
}
