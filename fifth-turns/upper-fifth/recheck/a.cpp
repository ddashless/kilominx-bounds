// Stage one: exact breadth-first search over all placements of the 8 corners of two adjacent faces, up to rotation.
// A state maps label l to the flag holding its reference sticker. Label 0 is held at its home flag.
// File y holds the states with label 1 at flag y. Only one file per symmetry class of y is stored.
// Word index: labels 2..6 as (rank among free slots)*3+twist, 39 bits for label 7, 5 bytes per word.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
#include <omp.h>
#include "geo.h"
using namespace std; typedef uint64_t u64; typedef unsigned char u8;
const u64 W=54ull*51*48*45*42, G=54*51*48*45, FULL=(1ull<<39)-1, SZ=W*5+64;
int H,s0; u8 L[8];
int sh(int f,int k){return f/3*3+(f%3+k)%3;}
int shiftOf(int f,int g){return (g%3-f%3+3)%3;}
u8 gen[24][60],inv[24][60];
u64 m60(uint32_t M){return _pdep_u64(M,0x249249249249249ull)*7;}
inline int rk(uint32_t M,int f){return 3*_mm_popcnt_u32(M&((1u<<(f/3))-1))+f%3;}
inline u64 ld(const u8*p){u64 x;memcpy(&x,p,8);return x&FULL;}
inline void st(u8*p,u64 x){memcpy(p,&x,5);}
// symmetry i: new state s'(l)=R sigma s sigma^-1(l), R brings label 0 home
struct Tr{int y2;u8 src[8];u8 q[8][60];bool ok;}; // for target label l: source label src[l], source flag q[l][target flag]
const u8*rotTo(int from,int to){for(auto&r:ROT)if(r[from]==to)return r;abort();}
Tr mk(int i,int y){ // y = label-1 flag of the source
  Tr t;const u8*S=SYM[i];u8 Si[60];for(int k=0;k<60;k++)Si[S[k]]=k;
  auto srcflag=[&](int l,int&lab,int&k){int f=Si[3*L[l]];lab=-1;for(int j=0;j<8;j++)if(L[j]==f/3)lab=j;k=f%3;if(lab<0)abort();};
  int a,k;srcflag(0,a,k);int f0=(a==0)?H:y;if(a>1)abort();
  const u8*R=rotTo(S[sh(f0,k)],H);u8 back[60];for(int z=0;z<60;z++)back[R[S[z]]]=z;
  for(int l=0;l<8;l++){srcflag(l,a,k);t.src[l]=a;for(int z=0;z<60;z++)t.q[l][z]=sh(back[z],(3-k)%3);}
  srcflag(1,a,k);f0=(a==0)?H:y;t.y2=R[S[sh(f0,k)]];return t;}
int canon[60],csym[60];vector<int>ys;
string dir="d";
string fn(int g,int y){return dir+"/"+to_string(g)+"_"+to_string(y);}
u8*mp(string f,bool w){int fd=open(f.c_str(),w?O_RDWR|O_CREAT:O_RDONLY,0644);if(fd<0){perror(f.c_str());exit(1);}
  if(w&&ftruncate(fd,SZ))abort();u8*p=(u8*)mmap(0,SZ,w?PROT_READ|PROT_WRITE:PROT_READ,MAP_SHARED,fd,0);if(p==MAP_FAILED){perror("mmap");exit(1);}close(fd);return p;}
u8 slots18[60][54];
inline void tr64(u64*a){u64 m=0xffffffffull;for(int j=32;j;j>>=1,m^=m<<j)for(int k=0;k<64;k=((k|j)+1)&~j){u64 t=((a[k]>>j)^a[k|j])&m;a[k]^=t<<j;a[k|j]^=t;}}
// iterate target prefixes (labels 2,3,4,5)
template<class Fn>void forG(int y,Fn fn){uint32_t M0=0xfffff&~(1u<<s0)&~(1u<<(y/3));
 #pragma omp parallel for schedule(dynamic)
 for(int ia=0;ia<54;ia++){int A[4];int fl[4][60],n[4];uint32_t M[5];
  auto fill=[&](int d,uint32_t m){n[d]=0;for(int s=0;s<20;s++)if(m>>s&1)for(int o=0;o<3;o++)fl[d][n[d]++]=3*s+o;};
  fill(0,M0);A[0]=fl[0][ia];M[0]=M0;M[1]=M0&~(1u<<(A[0]/3));fill(1,M[1]);
  for(int ic=0;ic<51;ic++){A[1]=fl[1][ic];M[2]=M[1]&~(1u<<(A[1]/3));fill(2,M[2]);
   for(int id=0;id<48;id++){A[2]=fl[2][id];M[3]=M[2]&~(1u<<(A[2]/3));fill(3,M[3]);
    for(int ie=0;ie<45;ie++){A[3]=fl[3][ie];fn((((u64)ia*51+ic)*48+id)*45+ie,A,M[3]&~(1u<<(A[3]/3)));}}}}}
inline u64 grp(uint32_t&M,const int*f){u64 r=0;static const int dim[4]={54,51,48,45};for(int i=0;i<4;i++){r=r*dim[i]+rk(M,f[i]);M&=~(1u<<(f[i]/3));}return r;}
// expand the stored file for canon y into the full file for x, x noncanonical. T maps target(x) -> source(canon)
void transform(int x,const u8*src,u8*dst){int y=canon[x];Tr t;bool ok=false;
  for(int i=0;i<4&&!ok;i++){t=mk(i,y);ok=t.y2==x;}if(!ok)abort();
  uint32_t S0=0xfffff&~(1u<<s0)&~(1u<<(y/3));bool sw=t.src[6]==7;if(!sw&&t.src[6]!=6)abort();
  forG(x,[&](u64 g,const int*A,uint32_t Mt){int f[4];for(int j=0;j<4;j++){int s=t.src[2+j];f[s-2]=t.q[2+j][A[j]];}
    uint32_t Ms=S0;const u8*p=src+grp(Ms,f)*42*5;u8*o=dst+g*42*5;
    // rows by source flag of label 6, bits by source flag of label 7
    u64 a[64]={0};int r=0;u64 any=0;for(int s=0;s<20;s++)if(Ms>>s&1)for(int k=0;k<3;k++,r++){u64 w=ld(p+5*r);any|=w;a[3*s+k]=_pdep_u64(w,m60(Ms&~(1u<<s)));}
    if(!any){memset(o,0,210);return;}
    if(sw)tr64(a);
    int bl=6,el=7;__m512i c=_mm512_setzero_si512();u8 cb[64]={0};for(int z=0;z<60;z++)cb[z]=t.q[el][z];c=_mm512_loadu_si512(cb);
    r=0;for(int s=0;s<20;s++)if(Mt>>s&1)for(int k=0;k<3;k++,r++){u64 w=a[t.q[bl][3*s+k]];w=_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(w),c);st(o+5*r,_pext_u64(w,m60(Mt&~(1u<<s))));}
  });}
void expand(int y,int x,const u8*src,u8*dst,const vector<int>&ms){ // dst |= moves from file x
  uint32_t S0=0xfffff&~(1u<<s0)&~(1u<<(x/3));int nm=ms.size();vector<__m512i>c(nm);
  for(int i=0;i<nm;i++){u8 b[64]={0};memcpy(b,inv[ms[i]],60);c[i]=_mm512_loadu_si512(b);}
  forG(y,[&](u64 g,const int*A,uint32_t Mt){u8*o=dst+g*210;u64 acc[42],all=FULL;for(int r=0;r<42;r++)all&=acc[r]=ld(o+5*r);if(all==FULL)return;
    u64 pm[42];int fl[42];int r=0;for(int s=0;s<20;s++)if(Mt>>s&1){u64 q=m60(Mt&~(1u<<s));for(int k=0;k<3;k++,r++){fl[r]=3*s+k;pm[r]=q;}}
    for(int i=0;i<nm;i++){const u8*v=inv[ms[i]];int f[4];for(int j=0;j<4;j++)f[j]=v[A[j]];uint32_t Ms=S0;const u8*p=src+grp(Ms,f)*210;
      for(r=0;r<42;r++){int z=v[fl[r]];u64 w=ld(p+5*rk(Ms,z));if(!w)continue;w=_pdep_u64(w,m60(Ms&~(1u<<(z/3))));
        acc[r]|=_pext_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(w),c[i]),pm[r]);}}
    for(r=0;r<42;r++)st(o+5*r,acc[r]);});}
u64 cnt(const u8*p){u64 n=0;
 #pragma omp parallel for reduction(+:n)
 for(u64 i=0;i<W;i++)n+=_mm_popcnt_u64(ld(p+5*i));return n;}
void init(){for(int i=0;i<8;i++)L[i]=LABS[0][i];s0=L[0];H=3*s0;
  for(int m=0;m<24;m++){const u8*R=rotTo(TURN[m][H],H);for(int k=0;k<60;k++)gen[m][k]=R[TURN[m][k]];for(int k=0;k<60;k++)inv[m][gen[m][k]]=k;}
  for(int y=0;y<60;y++){if(y/3==s0){canon[y]=-1;continue;}int b=y;for(int i=0;i<4;i++)b=min(b,mk(i,y).y2);canon[y]=b;if(b==y)ys.push_back(y);}}
#ifndef LIB
int main(int c,char**v){init();int maxd=atoi(v[1]);u8*buf=(u8*)mmap(0,SZ,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  map<int,int>orb;for(int y=0;y<60;y++)if(canon[y]>=0)orb[canon[y]]++;
  fprintf(stderr,"%zu files\n",ys.size());
  int d0=0;{ifstream f(dir+"/done");if(f)f>>d0;else{system(("mkdir -p "+dir).c_str());for(int y:ys){munmap(mp(fn(0,y),1),SZ);}
    int y=3*L[1];if(canon[y]!=y){ // home state sits in a stored file only if canonical
      Tr t;for(int i=0;i<4;i++){t=mk(i,y);if(t.y2==canon[y])break;}
      puts("home not canonical: using image");}
    // the home state is fixed by the reflections up to rotation, so its image in the canonical file is itself in standard form
    int cy=canon[y];if(cy!=y)abort();uint32_t M=0xfffff&~(1u<<s0)&~(1u<<(y/3));int f[4];for(int j=0;j<4;j++)f[j]=3*L[2+j];u64 g=grp(M,f);
    u64 w=g*42+rk(M,3*L[6]);M&=~(1u<<L[6]);u8*p=mp(fn(0,y),1);st(p+5*w,1ull<<rk(M,3*L[7]));munmap(p,SZ);
    ofstream(dir+"/done")<<0;}}
  for(int d=d0+1;d<=maxd;d++){double t0=omp_get_wtime();u64 tot=0;
    for(int y:ys){string of=fn(d&1,y);string cf=dir+"/c"+to_string(d)+"_"+to_string(y);u64 n;
      {ifstream f(cf);if(f>>n){tot+=n*orb[y];continue;}}
      u8*o=mp(of,1),*s=mp(fn(~d&1,y),0);
      #pragma omp parallel for
      for(int i=0;i<54;i++)memcpy(o+SZ/54*i,s+SZ/54*i,i==53?SZ-SZ/54*53:SZ/54);
      munmap(s,SZ);map<int,vector<int>>by;for(int m=0;m<24;m++)by[inv[m][y]].push_back(m);
      for(auto&[x,ms]:by){u8*q=mp(fn(~d&1,canon[x]),0);if(canon[x]==x)expand(y,x,q,o,ms);else{transform(x,q,buf);expand(y,x,buf,o,ms);}munmap(q,SZ);}
      n=cnt(o);munmap(o,SZ);sync();ofstream(cf)<<n;tot+=n*orb[y];}
    ofstream(dir+"/done")<<d;printf("depth<= %d: %llu  left %llu  %.0fs\n",d,(unsigned long long)tot,(unsigned long long)(555400722240ull-tot),omp_get_wtime()-t0);fflush(stdout);
    if(tot==555400722240ull)break;}}
#endif
