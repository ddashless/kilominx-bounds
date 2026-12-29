// Stage two: 12 corners, 4 faces. Orbits under the three faces of K (10 corners), one per contents of the 2 outer slots.
// Per orbit: every position reachable in n<=N0 moves is entered directly; for N0<n<=N1 one K-move is applied to all of
// the bitmap and every shortest word of length n ending in the fourth face is entered; after that only K-moves are applied.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <omp.h>
#include "geo.h"
using namespace std; typedef uint64_t u64; typedef unsigned char u8; typedef __m128i St;
const u64 NP=110224800ull, TOT=35712835200ull, SZ=NP*41+64;
u8 I[8][36];
struct H{size_t operator()(const array<u64,2>&a)const{return (a[0]*0x9E3779B97F4A7C15ull^a[1])*0xD6E8FEB86659FD93ull>>7;}};
inline int sh(int f,int k){return f/3*3+(f+k)%3;}
vector<vector<St>> S,SD; // spheres; SD: some shortest word ends (last applied move) in the fourth face
bool lt(const St&a,const St&b){return memcmp(&a,&b,16)<0;}
bool eq(const St&a,const St&b){return !memcmp(&a,&b,16);}
St app(const u8*p,St s){u8 b[16];_mm_storeu_si128((St*)b,s);for(int i=0;i<12;i++)b[i]=p[b[i]];return _mm_loadu_si128((St*)b);}
void spheres(int h){u8 b[16]={0};for(int i=0;i<12;i++)b[i]=3*i;S.push_back({_mm_loadu_si128((St*)b)});SD.push_back({});
  for(int d=1;d<=h;d++){vector<St>n,nd;for(int m=0;m<8;m++){for(auto&s:S[d-1]){St q=app(BMV[m],s);n.push_back(q);if(m>5)nd.push_back(q);}}
    auto fin=[&](vector<St>&v){sort(v.begin(),v.end(),lt);v.erase(unique(v.begin(),v.end(),eq),v.end());vector<St>o;for(auto&s:v)if(!binary_search(S[d-1].begin(),S[d-1].end(),s,lt)&&(d<2||!binary_search(S[d-2].begin(),S[d-2].end(),s,lt)))o.push_back(s);v=o;};
    fin(n);fin(nd);S.push_back(n);SD.push_back(nd);}}
alignas(64) u8 TB[6][210][2][3][6][128]; int Qid[1024];
void tables(){int c=0;for(int q=0;q<1024;q++)if(__builtin_popcount(q)==4)Qid[q]=c++;
  auto enc=[&](int Q,const int*f){int r[4];for(int i=0;i<4;i++){r[i]=__builtin_popcount(Q&((1<<f[i]/3)-1));Q&=~(1<<f[i]/3);}return (r[0]*3+r[1])*27+f[0]%3*9+f[1]%3*3+f[2]%3;};
  memset(TB,63,sizeof TB);
  for(int g=0;g<6;g++)for(int Q=0;Q<1024;Q++)if(__builtin_popcount(Q)==4)for(int P=0;P<2;P++)for(int s=0;s<3;s++){vector<char>seen(324);
    for(int j=0;j<324;j++){int r0=j/81,r1=j/27%3,r2=(P+r0+r1)&1,o[4]={j/9%3,j/3%3,j%3,0};o[3]=(s+9-o[0]-o[1]-o[2])%3;
      int q=Q,Q2=0,f[4];for(int i=0,r;i<4;i++){r=i==0?r0:i==1?r1:i==2?r2:0;int t=q;while(r--)t&=t-1;int sl=__builtin_ctz(t);q&=~(1<<sl);f[i]=I[g][3*sl+o[i]];Q2|=1<<f[i]/3;}
      int k=enc(Q2,f);if(seen[k]++)abort();auto&T=TB[g][Qid[Q]][P][s][j/64];T[j%64]=k>>3;T[64+j%64]=j%8*8+(k&7);}
    for(int j=324;j<384;j++){auto&T=TB[g][Qid[Q]][P][s][5];T[j%64]=63;T[64+j%64]=j%8*8;}}}
int P,Sg; // orbit constants: arrangement parity and twist sum of the ten inner labels
const __mmask64 M41=(1ull<<41)-1;
u64 closeK(const u8*src,u8*dst){u64 left=0;
 #pragma omp parallel for schedule(dynamic,4) reduction(+:left)
 for(int pq=0;pq<810;pq++){struct L{u64 i[6];int m[6];};L lv[7];int F[7][30],nF[7],Mt[7],pr[7],su[7];u64 base[7];
  for(int g=0;g<6;g++){lv[0].i[g]=0;lv[0].m[g]=1023;}Mt[0]=1023;pr[0]=0;su[0]=0;base[0]=0;
  auto rec=[&](auto&&self,int d)->void{int n=0;for(int s=0;s<10;s++)if(Mt[d]>>s&1)for(int o=0;o<3;o++)F[d][n++]=3*s+o;
    int lo=0,hi=n;if(d==0)lo=pq/27,hi=lo+1;if(d==1)lo=pq%27,hi=lo+1;
    for(int k=lo;k<hi;k++){int f=F[d][k];Mt[d+1]=Mt[d]&~(1<<f/3);pr[d+1]=pr[d]^(k/3&1);su[d+1]=(su[d]+f%3)%3;base[d+1]=base[d]*n+k;
      if(d<5){for(int g=0;g<6;g++){int z=I[g][f];int m=lv[d].m[g];lv[d+1].i[g]=lv[d].i[g]*n+3*__builtin_popcount(m&((1<<z/3)-1))+z%3;lv[d+1].m[g]=m&~(1<<z/3);}self(self,d+1);continue;}
      u64 b=base[6];__m512i cur=_mm512_maskz_loadu_epi8(M41,src+b*41);alignas(64)u64 a[8];_mm512_store_si512(a,cur);
      auto full=[&]{return (a[0]&a[1]&a[2]&a[3]&a[4])==~0ull&&(a[5]&15)==15;};
      if(!full()){int Q=Qid[Mt[6]],pp=P^pr[6],ss=(Sg+3-su[6])%3;
        for(int g=0;g<6;g++){int z=I[g][f];u64 i=lv[5].i[g]*15+3*__builtin_popcount(lv[5].m[g]&((1<<z/3)-1))+z%3;
          __m512i v=_mm512_maskz_loadu_epi8(M41,src+i*41);if(!_mm512_test_epi64_mask(v,v))continue;auto&T=TB[g][Q][pp][ss];
          for(int c=0;c<6;c++)a[c]|=_mm512_bitshuffle_epi64_mask(_mm512_permutexvar_epi8(_mm512_load_si512(T[c]),v),_mm512_load_si512(T[c]+64));}
        a[5]&=15;left+=324-_mm512_reduce_add_epi64(_mm512_popcnt_epi64(_mm512_load_si512(a)));}
      memcpy(dst+b*41,a,41);}};
  rec(rec,0);}
 return left;}
int lab[10];
inline void index(St s,const __m128i&ord,u64&byte,int&bit){static const __m128i dv=_mm_setr_epi8(0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5);
  alignas(16)u8 f[16];_mm_store_si128((St*)f,_mm_shuffle_epi8(s,ord));
  static const auto T=[]{array<array<u8,2>,36>t;for(int i=0;i<36;i++)t[i]={(u8)(i/3),(u8)(i%3)};return t;}();
  unsigned M=1023;u64 x=0;int n=30;for(int i=0;i<6;i++,n-=3){auto t=T[f[i]];x=x*n+3*_mm_popcnt_u32(_bzhi_u32(M,t[0]))+t[1];M&=~(1u<<t[0]);}
  auto t=T[f[6]],u=T[f[7]];int r0=_mm_popcnt_u32(_bzhi_u32(M,t[0]));M&=~(1u<<t[0]);int r1=_mm_popcnt_u32(_bzhi_u32(M,u[0]));
  int j=(r0*3+r1)*27+t[1]*9+u[1]*3+T[f[8]][1];byte=x*41+(j>>3);bit=j&7;}
struct Bk{vector<St>v;vector<uint32_t>o;};
Bk bucket(const vector<St>&A,int x,int y){Bk b;b.o.assign(36*36+1,0);auto key=[&](const St&s){const u8*p=(const u8*)&s;return p[x]*36+p[y];};
  for(auto&s:A)b.o[key(s)+1]++;for(int i=0;i<1296;i++)b.o[i+1]+=b.o[i];auto q=b.o;b.v.resize(A.size());for(auto&s:A)b.v[q[key(s)]++]=s;return b;}
u64 insertAll(u8*B,const Bk&A,const vector<St>&bs,int fx,int fy){u8 od[16];memset(od,0x80,16);for(int i=0;i<10;i++)od[i]=lab[i];__m128i ord=_mm_loadu_si128((St*)od);u64 n=0;
 #pragma omp parallel for schedule(dynamic,256) reduction(+:n)
 for(size_t bi=0;bi<bs.size();bi++){const u8*b=(const u8*)&bs[bi];alignas(64)u8 t[64]={0};int u=-1,v=-1;
   for(int l=0;l<12;l++)for(int k=0;k<3;k++){int z=sh(b[l],k);t[3*l+k]=z;if(z==fx)u=3*l+k;if(z==fy)v=3*l+k;}
   __m512i tb=_mm512_load_si512(t);uint32_t lo=A.o[u*36+v],hi=A.o[u*36+v+1];n+=hi-lo;u64 by[64];int bt[64];
   for(uint32_t i=lo;i<hi;i+=64){int m=min<uint32_t>(64,hi-i);
     for(int k=0;k<m;k++){index(_mm512_castsi512_si128(_mm512_permutexvar_epi8(_mm512_castsi128_si512(A.v[i+k]),tb)),ord,by[k],bt[k]);_mm_prefetch((char*)B+by[k],_MM_HINT_T0);}
     for(int k=0;k<m;k++){u8 w=1<<bt[k];if(!(__atomic_load_n(B+by[k],__ATOMIC_RELAXED)&w))__atomic_fetch_or(B+by[k],w,__ATOMIC_RELAXED);}}}
 return n;}
u64 count(const u8*B){u64 n=0;
 #pragma omp parallel for reduction(+:n)
 for(u64 i=0;i<SZ/8;i++){u64 w;memcpy(&w,B+8*i,8);n+=_mm_popcnt_u64(w);}return n;}
u8*big(){u8*p=(u8*)mmap(0,SZ+64,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);if(p==MAP_FAILED)abort();madvise(p,SZ,MADV_HUGEPAGE);return p;}
struct Orb{int x,y,fx,fy,w;};
vector<Orb> orbits(){vector<Orb>o;set<array<int,4>>seen;const u8*m=BSYM[0];u8 mi[36];for(int i=0;i<36;i++)mi[m[i]]=i;
  for(int x=0;x<12;x++)for(int y=0;y<12;y++)if(x!=y)for(int a=30;a<33;a++)for(int b=33;b<36;b++){if(seen.count({x,y,a,b}))continue;
    // mirror image: s'(l)=m(s(m^-1(l)))
    auto im=[&](int l,int f,int&l2,int&f2){int z=m[3*l];l2=z/3;f2=sh(m[f],0);/* flag 3l at f -> flag z at m[f]; the zero flag of l2 is z shifted by -z%3 */f2=sh(f2,(3-z%3)%3);};
    int l1,f1,l2,f2;im(x,a,l1,f1);im(y,b,l2,f2);if(f1/3==11){swap(l1,l2);swap(f1,f2);}if(f1/3!=10||f2/3!=11)abort();
    seen.insert({x,y,a,b});bool self=(array<int,4>{x,y,a,b}==array<int,4>{l1,l2,f1,f2});seen.insert({l1,l2,f1,f2});o.push_back({x,y,a,b,self?1:2});}
  return o;}
void initB(){for(int m=0;m<8;m++)for(int k=0;k<36;k++)I[m][BMV[m][k]]=k;tables();}
#ifndef LIB
int main(int c,char**v){int h=atoi(v[1]),N0=atoi(v[2]),N1=atoi(v[3]),D=atoi(v[4]);string log=v[5];int from=atoi(v[6]),to=atoi(v[7]);double lim=c>8?atof(v[8]):1e9;double T0=omp_get_wtime();
  initB();spheres(h);for(int i=0;i<=h;i++)fprintf(stderr,"sphere %d %zu ending4th %zu\n",i,S[i].size(),SD[i].size());
  auto O=orbits();u64 ws=0;for(auto&o:O)ws+=o.w;fprintf(stderr,"%zu orbits weight %llu\n",O.size(),(unsigned long long)ws);
  set<int>done;{ifstream f(log);string l;while(getline(f,l)){int i;if(sscanf(l.c_str(),"orbit %d",&i)==1&&l.find("END")!=string::npos)done.insert(i);}}
  u8*B=big(),*C=big();
  for(int i=from;i<min<int>(to,O.size());i++){if(done.count(i))continue;if(omp_get_wtime()-T0>lim)break;auto o=O[i];double t=omp_get_wtime();
    #pragma omp parallel for
    for(int k=0;k<1024;k++)memset(B+SZ/1024*k,0,k==1023?SZ-SZ/1024*1023:SZ/1024);
    int n=0;for(int l=0;l<12;l++)if(l!=o.x&&l!=o.y)lab[n++]=l;
    // twist sum: all twelve sum to 0. Parity: arrangement of all twelve is even; find the ten-label part.
    Sg=(6-o.fx%3-o.fy%3)%3;{int a[12];int q=0;for(int l=0;l<12;l++)a[l]=l==o.x?10:l==o.y?11:q++;P=0;for(int p=0;p<12;p++)for(int r=p+1;r<12;r++)P^=a[p]>a[r];}
    ostringstream os;os<<"orbit "<<i<<" x"<<o.x<<" y"<<o.y<<" f"<<o.fx<<" "<<o.fy<<" w"<<o.w;
    vector<Bk>bk(h+1);for(int k=0;k<=h;k++)bk[k]=bucket(S[k],o.x,o.y);double ti=0,tc=0;
    for(int n=0;n<=N0;n++){int a=min(n,h);insertAll(B,bk[a],S[n-a],o.fx,o.fy);if(n==N0||c>9)os<<" |"<<n<<":"<<count(B);}
    ti=omp_get_wtime()-t;u64 left=0;
    for(int n=N0+1;n<=D;n++){double t1=omp_get_wtime();left=closeK(B,C);swap(B,C);double t2=omp_get_wtime();tc+=t2-t1;
      if(n<=N1){insertAll(B,bk[h],SD[n-h],o.fx,o.fy);left=TOT-count(B);ti+=omp_get_wtime()-t2;}os<<" |"<<n<<":"<<TOT-left;if(!left)break;}
    if(left&&left<=100000){ofstream f(log+".left",ios::app);u64 k=0;for(u64 p=0;p<NP;p++)for(int j=0;j<324;j++)if(!(B[p*41+j/8]>>(j%8)&1))f<<"left "<<i<<" "<<p<<" "<<j<<"\n",k++;if(k!=left)abort();}
    os<<" LEFT "<<left<<" ins "<<ti<<" close "<<tc<<" END";ofstream(log,ios::app)<<os.str()<<endl;cout<<os.str()<<endl;}}
#endif
