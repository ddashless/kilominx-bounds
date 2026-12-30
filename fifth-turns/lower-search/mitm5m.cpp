// Kilominx: prove that position g has no solution of cost <= LA+LAS+LB+LBS (up to whole-puzzle rotation).
// a = (word of cost LA)(suffix LAS) from solved, b = (word of cost <=LB)(suffix LBS) from g; meet in the middle, one class of corners 0-4 at a time.
// usage: mitm metric LA LAS LB LBS mode(0 none,1 reduce a-list by H,2 reduce classes by H) gfile out [firstclass nclass | sample k]
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
#include <sys/mman.h>
using namespace std; typedef uint64_t u64;typedef uint32_t u32;typedef uint16_t u16;typedef uint8_t u8;
#ifdef FIFTH
typedef u32 MK; const int CS=24; const bool Q5=true;
#else
typedef u16 MK; const int CS=12; const bool Q5=false;
#endif
int M[120][120],In[120],st6[6],cor[120],R[12][5],ad[12][12],fr[60][12],inF[12][20],home_[20];u8 act[12][5][64];u16 pr[3600];
const u64 C=0x9E3779B97F4A7C15ull|1;
struct St{alignas(32) u8 s[32];};
static inline u32 cidx(const u8*x){return (u32)pr[x[1]*60+x[2]]*3600+x[3]*60+x[4];}
static inline int cost(int i){return Q5&&(i==2||i==3)?2:1;}
static inline u32 dmask(int f,int i){ // right-descent mask bits
 if(!Q5)return 1u<<f; return (i==1?1u:i==4?2u:3u)<<(2*f);}
static inline u32 fmask(int f,int i){ // which right-descents a first syllable forbids (g*g allowed as a split of g^2)
 if(!Q5)return 1u<<f; return (i==1?2u:i==4?1u:3u)<<(2*f);}
static inline u32 rotm(u32 m,int r){u32 o=0;if(!Q5){while(m){int f=__builtin_ctz(m);m&=m-1;o|=1u<<fr[r][f];}}else for(int f=0;f<12;f++)o|=(m>>(2*f)&3)<<(2*fr[r][f]);return o;}
void norm(St&x){int r=In[x.s[0]];for(int i=0;i<20;i++)x.s[i]=M[r][x.s[i]];}
static inline u32 csum(const u8*s){u32 h=0;for(int i=13;i<20;i++)h=h*61+s[i];h*=2654435761u;return h>>28;}
static inline u64 spread(u32 m){return _pdep_u64(m,0xC0C0C0C0C0C0C0C0ull);} // 16 bits into the top 2 bits of each byte
const u64 LOW=0x3F3F3F3F3F3F3F3Full;
static inline u64 key8(const u8*s){u64 k;memcpy(&k,s+5,8);return k;}
struct W{St x;u32 forb,D;int c;};
W ext(const W&w,int f,int i){W o;const u8*t=act[f][i];for(int k=0;k<20;k++)o.x.s[k]=t[w.x.s[k]];o.c=w.c+cost(i);u32 nf=1u<<f,nd=dmask(f,i);for(int a=0;a<12;a++)if(a!=f&&ad[f][a]!=1){if((w.forb>>a&1)||a<f)nf|=1u<<a;nd|=w.D&dmask(a,2);}o.forb=nf;o.D=nd;return o;}
template<class F>void dfs(const W&w,int lim,F&&fn){fn(w);if(w.c==lim)return;for(int f=0;f<12;f++)if(!(w.forb>>f&1))for(int i=1;i<5;i++)if(w.c+cost(i)<=lim)dfs(ext(w,f,i),lim,fn);}
struct Sym{int h,k,ip[20],t[20];};vector<Sym>H;
void conj(const Sym&q,const St&x,St&o,int n){for(int i=0;i<n;i++)o.s[i]=M[q.h][M[x.s[q.ip[i]]][q.t[i]]];int r=In[o.s[0]];for(int i=0;i<n;i++)o.s[i]=M[r][o.s[i]];}
void*big(size_t n){n=(n+(2<<20)+63)/(2<<20)*(2<<20);void*p=aligned_alloc(2<<20,n);assert(p);madvise(p,n,MADV_HUGEPAGE);return p;}
struct List{u32*off=0;u64*e=0;u32*m=0;u64*ex=0;u64 n=0;};
// build list of normalised states; exact => only cost==lim
template<class K>void build(List&L,const St&start,int lim,bool exact,bool extra,bool lex,K&&keep){vector<W>pre;W r;r.x=start;r.forb=r.D=0;r.c=0;int p=min(lim,Q5?3:2);vector<W>small;
 dfs(r,p,[&](const W&w){if(w.c==p)pre.push_back(w);else small.push_back(w);});
 if(Q5){ // words that jump over cost p (a double turn from p-1)
  vector<W>j;for(auto&w:small)if(w.c==p-1&&p<lim)for(int f=0;f<12;f++)if(!(w.forb>>f&1))for(int i=2;i<4;i++)j.push_back(ext(w,f,i));for(auto&w:j)pre.push_back(w);}
 size_t nb=(size_t)3078*3600;vector<u32>cnt(nb+1,0);
 auto each=[&](auto&&fn){
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t q=0;q<=pre.size();q++){auto g=[&](const W&w){if(exact&&w.c!=lim)return;W z=w;int r=In[z.x.s[0]];norm(z.x);z.D=rotm(w.D,r);{u32 m=w.forb;z.forb=0;while(m){int f=__builtin_ctz(m);m&=m-1;z.forb|=1u<<fr[r][f];}}if(keep(z))fn(z);};
   if(q==pre.size()){for(auto&w:small)g(w);}else dfs(pre[q],lim,g);}};
 each([&](const W&z){__atomic_fetch_add(&cnt[cidx(z.x.s)+1],1u,__ATOMIC_RELAXED);});
 u64 s=0;for(size_t i=0;i<=nb;i++){s+=cnt[i];assert(s<(1ull<<32));cnt[i]=s;}L.n=s;L.off=(u32*)big((nb+1)*4);memcpy(L.off,cnt.data(),(nb+1)*4);
 L.e=(u64*)big(s*8+128);L.m=(u32*)big(s*4+128);if(extra)L.ex=(u64*)big(s*8+128);
 each([&](const W&z){u32 p=__atomic_fetch_add(&cnt[cidx(z.x.s)],1u,__ATOMIC_RELAXED);L.e[p]=key8(z.x.s);u32 mk=z.D;if(lex)for(int f=0;f<12;f++)if((z.forb>>f&1)&&!(z.D>>(2*f)&3))mk|=3u<<(2*f);L.m[p]=mk|(csum(z.x.s)<<CS);if(extra){u64 k=0;memcpy(&k,z.x.s+13,7);L.ex[p]=k;}});
}
struct Suf{size_t n=0;u8*T=0;vector<vector<u8>>inv;vector<u32>F;vector<u64>F8;};
void sufs(Suf&S,int lim){W r;for(int i=0;i<20;i++)r.x.s[i]=home_[i];r.forb=r.D=0;r.c=0;struct Z{array<u8,64>t;u32 F;};vector<Z>z;
 // enumerate words together with their 60-table and first-able faces
 function<void(const W&,array<u8,64>,vector<pair<int,int>>&)>go=[&](const W&w,array<u8,64>t,vector<pair<int,int>>&h){if(w.c==lim){Z q;q.t=t;q.F=0;for(size_t i=0;i<h.size();i++){bool ok=1;for(size_t j=0;j<i;j++)if(h[j].first==h[i].first||ad[h[j].first][h[i].first]==1)ok=0;if(ok)q.F|=fmask(h[i].first,h[i].second);}z.push_back(q);return;}
  for(int f=0;f<12;f++)if(!(w.forb>>f&1))for(int i=1;i<5;i++)if(w.c+cost(i)<=lim){array<u8,64>u{};for(int s=0;s<60;s++)u[s]=act[f][i][t[s]];h.push_back({f,i});go(ext(w,f,i),u,h);h.pop_back();}};
 array<u8,64>id{};for(int s=0;s<60;s++)id[s]=s;vector<pair<int,int>>h;go(r,id,h);
 S.n=z.size();S.T=(u8*)big(64*S.n);S.inv.assign(60,vector<u8>(S.n+64));S.F.resize(S.n);S.F8.resize(S.n);
 for(size_t i=0;i<S.n;i++){int r=In[z[i].t[0]];memset(S.T+64*i,0,64);for(int s=0;s<60;s++){int y=M[r][z[i].t[s]];S.T[64*i+s]=y;S.inv[y][i]=s;}S.F[i]=z[i].F;S.F8[i]=spread(z[i].F);}}
const int BMAX=28;
struct Th{vector<u64>b1,b2,b3,ak,bk;vector<u32>aw,bc;};
u64 perm8(u64 e,const u8*T){u8 b[8];memcpy(b,&e,8);for(int i=0;i<8;i++)b[i]=T[b[i]&63];memcpy(&e,b,8);return e;}
// run over all suffixes for one class; calls fn(suffix, base, count)
template<class F>static inline void runs(const List&L,const Suf&S,const u8*sg,F&&fn,size_t step=64){const u8*c1=S.inv[sg[1]].data(),*c2=S.inv[sg[2]].data(),*c3=S.inv[sg[3]].data(),*c4=S.inv[sg[4]].data();
 const size_t Bt=64;u32 ix[Bt],lo[Bt],hi[Bt];
 for(size_t w=0;w<S.n;w+=step){size_t m=min(Bt,S.n-w);
  for(size_t j=0;j<m;j++)ix[j]=(u32)pr[c1[w+j]*60+c2[w+j]]*3600+c3[w+j]*60+c4[w+j],_mm_prefetch((char*)&L.off[ix[j]],_MM_HINT_T0);
  for(size_t j=0;j<m;j++){lo[j]=L.off[ix[j]];hi[j]=L.off[ix[j]+1];const char*p=(char*)(L.e+lo[j]);_mm_prefetch(p,_MM_HINT_T0);_mm_prefetch(p+64,_MM_HINT_T0);_mm_prefetch((char*)(L.m+lo[j]),_MM_HINT_T0);}
  for(size_t j=0;j<m;j++)if(hi[j]>lo[j])fn(w+j,lo[j],hi[j]-lo[j]);}}
int main(int c,char**v){
 {ifstream f("geo2.txt");for(auto&r:M)for(int&x:r)f>>x;for(int&x:st6)f>>x;for(int&x:cor)f>>x;assert(f);}
 {ifstream g("geo.txt");int d;for(int i=0;i<3660;i++)g>>d;for(auto&r:R)for(int&x:r)g>>x;for(auto&r:inF)for(int&x:r)g>>x;for(auto&r:ad)for(int&x:r)g>>x;assert(g);}
 for(int a=0;a<120;a++)for(int b=0;b<120;b++)if(!M[a][b])In[a]=b;
 for(int f=0;f<12;f++)for(int i=0;i<5;i++){memset(act[f][i],0,64);for(int s=0;s<60;s++)act[f][i][s]=inF[f][cor[s]]?M[R[f][i]][s]:s;}
 for(int r=0;r<60;r++)for(int f=0;f<12;f++){int x=M[M[r][R[f][1]]][In[r]];for(int h=0;h<12;h++)if(R[h][1]==x)fr[r][f]=h;}
 for(int q=0;q<20;q++)for(int s=0;s<60;s++)if(cor[s]==q){home_[q]=s;break;}
 assert(home_[0]==0);int np=0;for(int a=0;a<60;a++)for(int b=0;b<60;b++)pr[a*60+b]=(cor[a]&&cor[b]&&cor[a]!=cor[b])?np++:0;assert(np==3078);
 int LA=atoi(v[2]),LAS=atoi(v[3]),LB=atoi(v[4]),LBS=atoi(v[5]),mode=atoi(v[6]);assert(atoi(v[1])==(int)Q5);
 St g;memset(&g,0,sizeof g);{ifstream f(v[7]);for(int i=0;i<20;i++){int x;f>>x;g.s[i]=x;}assert(f);}
 auto full=[&](const St&q,array<int,120>&F){for(int i=0;i<20;i++)for(int t:st6)F[M[home_[i]][t]]=M[q.s[i]][t];};
 auto syms=[&](const St&g){vector<Sym>H;array<int,120>F;full(g,F);for(int h=0;h<120;h++){int k=M[F[h]][In[F[0]]];bool ok=(h<60)==(k<60);for(int x=0;x<120&&ok;x++)ok=F[M[h][x]]==M[k][F[x]];if(!ok)continue;Sym q;q.h=h;q.k=k;for(int i=0;i<20;i++){int fl=M[In[h]][home_[i]];q.ip[i]=cor[fl];q.t[i]=M[In[home_[cor[fl]]]][fl];}H.push_back(q);}return H;};
 H=syms(g);
 if(mode==2){bool done=0;for(int h0=0;h0<60&&!done;h0++){array<int,120>F;full(g,F);St g2=g;for(int i=0;i<20;i++)g2.s[i]=F[M[In[h0]][home_[i]]];auto H2=syms(g2);vector<Sym>K;for(auto&q:H2){bool in=1;for(int i=0;i<5;i++)in&=q.ip[i]<5;if(in)K.push_back(q);}if(K.size()==H.size()||(getenv("PART")&&(int)K.size()>=atoi(getenv("PART")))){g=g2;H=K;done=1;}}if(!done){puts("no H-invariant face");return 1;}}
 if(mode==0)H.resize(1);
 printf("g:");for(int i=0;i<20;i++)printf(" %d",g.s[i]);printf("  |H used|=%zu\n",H.size());
 St e;memset(&e,0,sizeof e);for(int i=0;i<20;i++)e.s[i]=home_[i];
 if(getenv("SWAP")){swap(e,g);printf("SWAPPED: A from g, B from solved\n");}
 double t0=omp_get_wtime();List A,B;
 auto all=[](const W&){return true;};
 build(A,e,LA,true,false,mode!=1,[&](const W&z){if(mode!=1)return true;St o;for(size_t i=1;i<H.size();i++){conj(H[i],z.x,o,20);if(memcmp(o.s,z.x.s,20)<0)return false;}return true;});
 printf("A list %llu  %.0fs\n",(unsigned long long)A.n,omp_get_wtime()-t0);fflush(stdout);
 build(B,g,LB,false,true,true,all);
 Suf SA,SB;sufs(SA,LAS);sufs(SB,LBS);
 printf("B list %llu suffixes %zu %zu  %.0fs\n",(unsigned long long)B.n,SA.n,SB.n,omp_get_wtime()-t0);fflush(stdout);
 // classes
 vector<u32>cls;for(int a=0;a<60;a++)for(int b=0;b<60;b++)for(int d=0;d<60;d++)for(int f=0;f<60;f++){int u=cor[a],w=cor[b],y=cor[d],z=cor[f];if(!u||!w||!y||!z||u==w||u==y||u==z||w==y||w==z||y==z)continue;
  if(mode==2){St x,o;x.s[0]=0;x.s[1]=a;x.s[2]=b;x.s[3]=d;x.s[4]=f;u32 me=cidx(x.s);bool ok=1;for(size_t i=1;i<H.size()&&ok;i++){conj(H[i],x,o,5);if(cidx(o.s)<me)ok=0;}if(!ok)continue;}
  cls.push_back(((a*60+b)*60+d)*60+f);}
 {mt19937 r(12345);shuffle(cls.begin(),cls.end(),r);} // fixed order; any prefix is a fair sample
 size_t N=cls.size(),c0=0,c1=N;if(c>9)c0=atoll(v[9]);if(c>10)c1=min(N,c0+(size_t)atoll(v[10]));
 vector<u32>only;if(getenv("CLASS")){stringstream ss(getenv("CLASS"));string w;while(getline(ss,w,','))only.push_back(stoul(w));cls=only;c0=0;c1=only.size();}
 printf("classes %zu, running %zu..%zu\n",N,c0,c1);fflush(stdout);
 const bool prof=getenv("PROF");
 // small ball for verification
 unordered_map<string,int>ball;{W r;r.x=e;r.forb=r.D=0;r.c=0;dfs(r,min(3,LA),[&](const W&w){St z=w.x;norm(z);string k((char*)z.s,20);auto it=ball.find(k);if(it==ball.end()||it->second>w.c)ball[k]=w.c;});}
 atomic<u64> tm_[5]{};atomic<u64> na{0},nb{0},nas{0},n13{0},ncs{0},sol{0};atomic<size_t>done{0};FILE*out=fopen(v[8],"a");
 size_t CH=c1-c0>4096?64:1;vector<char>fin((c1-c0+CH-1)/CH,0);
 // chunk log: finished chunks are skipped on restart; TLIM stops taking new chunks after that many seconds
 string ck=string(v[8])+".chunks";double tlim=getenv("TLIM")?atof(getenv("TLIM")):1e18;size_t had=0;{ifstream f(ck);size_t x,b;string rest;while(f>>x>>b&&getline(f,rest))if(b==CH&&x%CH==c0%CH&&x>=c0&&(x-c0)/CH<fin.size()&&!fin[(x-c0)/CH])fin[(x-c0)/CH]=1,had++;}FILE*ckf=fopen(ck.c_str(),"a");printf("chunks already done %zu of %zu\n",had,fin.size());fflush(stdout);size_t low=0;double t1=omp_get_wtime(),tl=t1;
 #pragma omp parallel
 {Th t;t.b1.resize(1<<(BMAX-6));t.b2=t.b3=t.b1;t.bc.resize(SB.n+1);
  const __m512i mc=_mm512_set1_epi64(C);
  #pragma omp for schedule(dynamic,1)
  for(size_t ch=0;ch<fin.size();ch++){if(fin[ch]||omp_get_wtime()-t0>tlim||(getenv("SKIPCH")&&strstr(getenv("SKIPCH"),(","+to_string(ch)+",").c_str())))continue;u64 sol0=sol;for(size_t q=c0+ch*CH;q<min(c1,c0+(ch+1)*CH);q++){u32 x=cls[q];u8 sg[5]={0,(u8)(x/216000),(u8)(x/3600%60),(u8)(x/60%60),(u8)(x%60)};
   u64 zz=__rdtsc();u64 est=0;runs(B,SB,sg,[&](size_t,u32,u32 n){est+=n;},64);u64 ea=0;runs(A,SA,sg,[&](size_t,u32,u32 n){ea+=n;},64);int sl=0;while((est>>sl)>100000000||(double)ea*est*0.16/(1<<27)/pow(4.,sl)>3e7)sl++;if(getenv("SL"))sl=max(sl,atoi(getenv("SL")));printf("class %u est %llu ea %llu sl %d\n",x,(unsigned long long)est,(unsigned long long)ea,sl);fflush(stdout);if(getenv("HEAVY")&&sl>=atoi(getenv("HEAVY"))){
#pragma omp critical
{fprintf(out,"HEAVY q %zu class %u est %llu ea %llu sl %d\n",q,x,(unsigned long long)est,(unsigned long long)ea,sl);fflush(out);}
continue;}
int BB=23;while(BB<BMAX&&max(est,ea/4)>>sl>(1ull<<(BB-1)))BB++;const size_t wn=1ull<<(BB-6); // big classes are cut into slices by the top bits of the key
   const __m512i vs=_mm512_set1_epi64(sl);
   for(u64 part=0;part<(1ull<<sl);part++){if(const char*ps=getenv("PSEL")){if((int)(part&3)!=atoi(ps))continue;printf("slice %llu of %llu\n",(unsigned long long)part,1ull<<sl);fflush(stdout);}const __m512i vp=_mm512_set1_epi64(part);auto insl=[&](__mmask8 k,__m512i e){return sl?_mm512_mask_cmpeq_epi64_mask(k,_mm512_srli_epi64(e,64-sl),vp):k;};
   fill_n(t.b1.begin(),wn,0);fill_n(t.b2.begin(),wn,0);
   u64 z0=__rdtsc();size_t bn=0;u64*b1=t.b1.data();if(t.bk.size()<4096)t.bk.resize(1<<22);
   vector<u32>&bc=t.bc;size_t lw=0;bc.assign(SB.n+1,0);
   runs(B,SB,sg,[&](size_t w,u32 lo,u32 n){for(;lw<=w;lw++)bc[lw]=bn;if(bn+n+8>t.bk.size())t.bk.resize(t.bk.size()*2);u64*o=t.bk.data();__m512i T=_mm512_load_si512(SB.T+64*w);__m256i F=_mm256_set1_epi32(SB.F[w]);
    for(u32 i=0;i<n;i+=8){__mmask8 lm=n-i>=8?255:(1<<(n-i))-1;__m512i e=_mm512_loadu_si512(B.e+lo+i);__mmask8 k=_mm256_mask_testn_epi32_mask(lm,_mm256_loadu_si256((__m256i*)(B.m+lo+i)),F);if(!k)continue;e=_mm512_permutexvar_epi8(e,T);e=_mm512_mullo_epi64(e,mc);k=insl(k,e);_mm512_storeu_si512(o+bn,_mm512_maskz_compress_epi64(k,e));bn+=__builtin_popcount(k);}});
   for(;lw<=SB.n;lw++)bc[lw]=bn;
   const u64*bk=t.bk.data();for(size_t i=0;i<bn;i++){u64 h=(bk[i]<<sl)>>(64-BB);b1[h>>6]|=1ull<<(h&63);}
   u64 z1=__rdtsc();tm_[0]+=z1-z0;size_t an=0;if(t.ak.size()<4096)t.ak.resize(1<<21),t.aw.resize(1<<21);u64 raw=0;const __m512i m63=_mm512_set1_epi64(63),one=_mm512_set1_epi64(1);
   runs(A,SA,sg,[&](size_t w,u32 lo,u32 n){if(an+n+8>t.ak.size())t.ak.resize(t.ak.size()*2),t.aw.resize(t.aw.size()*2);__m512i T=_mm512_load_si512(SA.T+64*w);__m256i F=_mm256_set1_epi32(SA.F[w]);
    for(u32 i=0;i<n;i+=8){__mmask8 lm=n-i>=8?255:(1<<(n-i))-1;__m512i e=_mm512_loadu_si512(A.e+lo+i);__mmask8 k=_mm256_mask_testn_epi32_mask(lm,_mm256_loadu_si256((__m256i*)(A.m+lo+i)),F);if(!k)continue;e=_mm512_permutexvar_epi8(e,T);e=_mm512_mullo_epi64(e,mc);k=insl(k,e);if(!k)continue;raw+=__builtin_popcount(k);
     __m512i h=_mm512_srli_epi64(_mm512_sllv_epi64(e,vs),64-BB);__m512i wd=_mm512_mask_i64gather_epi64(one,k,_mm512_srli_epi64(h,6),b1,8);k=_mm512_mask_test_epi64_mask(k,wd,_mm512_sllv_epi64(one,_mm512_and_si512(h,m63)));
     if(k){_mm512_storeu_si512(t.ak.data()+an,_mm512_maskz_compress_epi64(k,e));_mm256_storeu_si256((__m256i*)(t.aw.data()+an),_mm256_set1_epi32(w));an+=__builtin_popcount(k);}}});
   u64 z2=__rdtsc();tm_[1]+=z2-z1;na+=raw;nb+=bn;nas+=an;
   // narrow both sides, then sort the few left
   auto i2=[BB](u64 k){return (k*0xD6E8FEB86659FD93ull)>>(64-BB);};u64*b2=t.b2.data();for(size_t i=0;i<an;i++){u64 h=i2(t.ak[i]);b2[h>>6]|=1ull<<(h&63);}
   vector<pair<u64,u32>>bs;for(size_t i=0;i<bn;i++){u64 h=i2(bk[i]);if(b2[h>>6]>>(h&63)&1)bs.push_back({bk[i],(u32)i});}
   auto i3=[BB](u64 k){return (k*0xA0761D6478BD642Full)>>(64-BB);};fill_n(t.b3.begin(),wn,0);u64*b3=t.b3.data();for(auto&z:bs){u64 h=i3(z.first);b3[h>>6]|=1ull<<(h&63);}
   vector<pair<u64,u32>>as;for(size_t i=0;i<an;i++){u64 h=i3(t.ak[i]);if(b3[h>>6]>>(h&63)&1)as.push_back({t.ak[i],t.aw[i]});}
   u64 z3=__rdtsc();tm_[2]+=z3-z2;sort(as.begin(),as.end());
   for(auto&z:bs){auto it=lower_bound(as.begin(),as.end(),make_pair(z.first,0u));for(;it!=as.end()&&it->first==z.first;++it){n13++;
     u32 w=it->second;u32 bw=upper_bound(bc.begin(),bc.end(),z.second)-bc.begin()-1;
     u8 p[5]={0};for(int j=1;j<5;j++)p[j]=SB.inv[sg[j]][bw];u32 ci=cidx(p);const u8*T=SB.T+64*bw;
     for(u32 i=B.off[ci];i<B.off[ci+1];i++)if(perm8(B.e[i],T)*C==z.first&&!(B.m[i]&SB.F[bw])){St y;memset(&y,0,sizeof y);for(int j=0;j<5;j++)y.s[j]=sg[j];u64 k=perm8(B.e[i],T);memcpy(y.s+5,&k,8);for(int j=0;j<7;j++)y.s[13+j]=T[B.ex[i]>>(8*j)&255];
       St u;memset(&u,0,sizeof u);for(int j=0;j<20;j++)u.s[j]=SA.inv[y.s[j]][w];u32 cs=csum(u.s),bi=cidx(u.s);bool hit=0;for(u32 j=A.off[bi];j<A.off[bi+1];j++)if(A.e[j]==key8(u.s)&&(A.m[j]>>CS)==cs)hit=1;if(!hit)continue;ncs++;
       // full check: is u within LA of solved? peel words of cost <= LA-3, look up ball
       W r;r.x=u;r.forb=r.D=0;r.c=0;bool ok=0;dfs(r,max(0,LA-3),[&](const W&q){if(ok)return;St n=q.x;norm(n);if(ball.count(string((char*)n.s,20)))ok=1;});
       if(ok){sol++;
        #pragma omp critical
        {fprintf(out,"SOLUTION class %u suffixA %u entryA %u suffixB %u state",x,w,i,bw);for(int j=0;j<20;j++)fprintf(out," %d",y.s[j]);fprintf(out,"\n");fflush(out);}}}}}
   tm_[3]+=__rdtsc()-z3;}if(prof)printf("Q %llu %llu %d %d %.1f\n",(unsigned long long)est,(unsigned long long)ea,sl,BB,(__rdtsc()-zz)/1e6);done++;}
   #pragma omp critical
   {fin[ch]=1;fprintf(ckf,"%zu %zu sol %llu\n",c0+ch*CH,CH,(unsigned long long)(sol-sol0));fflush(ckf);while(low<fin.size()&&fin[low])low++;double now=omp_get_wtime();if(now-tl>30||low==fin.size()){tl=now;fprintf(out,"next %zu of %zu done %zu  t %.0fs  a %llu a1 %llu b %llu n13 %llu ncs %llu sol %llu\n",min(c1,c0+low*CH),N,(size_t)done,now-t1,(unsigned long long)na,(unsigned long long)nas,(unsigned long long)nb,(unsigned long long)n13,(unsigned long long)ncs,(unsigned long long)sol);fflush(out);}}
  }}
 printf("Gcycles b %.1f a %.1f narrow %.1f join %.1f\n",tm_[0]/1e9,tm_[1]/1e9,tm_[2]/1e9,tm_[3]/1e9);
 {size_t left=0;for(char q:fin)left+=!q;printf("CHUNKS LEFT %zu\n",left);}
 fclose(out);printf("done %zu in %.1fs: a %llu (survive %llu) b %llu n13 %llu ncs %llu SOL %llu\n",(size_t)done,omp_get_wtime()-t1,(unsigned long long)na,(unsigned long long)nas,(unsigned long long)nb,(unsigned long long)n13,(unsigned long long)ncs,(unsigned long long)sol);
}
