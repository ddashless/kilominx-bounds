// Independent recheck: is Z o R (R = 60 rotations) a product of at most LA+LB+LA+LB face turns?
// x = a o b, y = a o b (a<=LA, b<=LB turns); look for x = Z o y o r.  Tuple x^-1(T) modulo rotation
// is the bucket; the same bucket for y uses Z^-1(T).  Both sides of a bucket are listed in full and joined.
#include <immintrin.h>
#include <sys/mman.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <string>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
typedef array<u8,60> Pm;
Pm rot[60]; int rotf[60][12]; int com[12][12]; Pm mv[48], Z; int T20[20]; vector<Pm> sym;
int toZero[60];                    // rotation taking sticker s to sticker 0
int LA=5, LB=4;
static Pm inv(const Pm&a){Pm r;for(int i=0;i<60;i++)r[a[i]]=i;return r;}
static Pm comp(const Pm&a,const Pm&b){Pm r;for(int i=0;i<60;i++)r[i]=a[b[i]];return r;}

template<class F> void words(int maxl,F f){   // every reduced word once (commuting faces in fixed order)
  struct R{ static void go(int d,int maxl,const Pm&ia,int forb,int init,int all,F&f){
    f(d,ia,forb,init);
    if(d==maxl) return;
    for(int g=0;g<12;g++) if(!(forb>>g&1)){
      int nf=1<<g; for(int h=0;h<12;h++) if(com[g][h] && ((forb>>h&1)||h<g)) nf|=1<<h;
      bool front=true; for(int h=0;h<12;h++) if((all>>h&1)&&!com[g][h]) front=false;
      for(int k=0;k<4;k++){ // (a o m)^-1 = m^-1 o a^-1, and m^-1 is turn 3-k
        go(d+1,maxl,comp(mv[g*4+3-k],ia),nf,init|(front?1<<g:0),all|1<<g,f); }
    } } };
  Pm id; for(int i=0;i<60;i++) id[i]=i;
  R::go(0,maxl,id,0,0,0,f);
}
static void* big(size_t n){ void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
  if(p==MAP_FAILED){perror("mmap");exit(1);} madvise(p,n,MADV_HUGEPAGE); return p; }

const int NU=216000;
struct Side{ u8*im; u16*fb; u16*u5,*u6; u32*idx; u32 n; } side[2];   // a-words grouped by normalised a^-1(T1..T4)
static inline int uid(int a,int b,int c){return (a*60+b)*60+c;}
void buildSide(Side&S,const int*t){
  u32 n=0; S.idx=(u32*)big((NU+1)*4);
  auto norm=[&](const Pm&ia)->int{return toZero[ia[t[0]]];};
  words(LA,[&](int,const Pm&ia,int,int){ const Pm&g=rot[norm(ia)]; S.idx[uid(g[ia[t[1]]],g[ia[t[2]]],g[ia[t[3]]])]++; n++; });
  S.n=n; u32 c=0; for(int i=0;i<=NU;i++){u32 k=i<NU?S.idx[i]:0; S.idx[i]=c; c+=k;}
  S.im=(u8*)big((size_t)n*16+64); S.fb=(u16*)big((size_t)n*2+64); S.u5=(u16*)big((size_t)n*2+64); S.u6=(u16*)big((size_t)n*2+64);
  vector<u32> pos(S.idx,S.idx+NU);
  words(LA,[&](int d,const Pm&ia,int forb,int){ int gi=norm(ia); const Pm&g=rot[gi];
    u32 p=pos[uid(g[ia[t[1]]],g[ia[t[2]]],g[ia[t[3]]])]++;
    for(int j=0;j<16;j++) S.im[(size_t)p*16+j]=g[ia[t[4+j]]];
    S.u5[p]=S.im[(size_t)p*16]; S.u6[p]=S.im[(size_t)p*16+1];
    int F=0; for(int f=0;f<12;f++) if(forb>>f&1) F|=1<<rotf[gi][f];
    S.fb[p]=F|(d?1<<12:0)|1<<15; });
}
// b-words: cb = normalised b^-1 with cb(0)=0; cols[s][i] = cb_i^-1(s)
u32 nB; u8*cb; u8*cols; u16*ini;
void buildB(){
  nB=0; words(LB,[&](int,const Pm&,int,int){nB++;});
  cb=(u8*)big((size_t)nB*64); cols=(u8*)big((size_t)nB*60); ini=(u16*)big((size_t)nB*2);
  u32 i=0; words(LB,[&](int d,const Pm&ib,int,int in){ Pm c=comp(rot[toZero[ib[0]]],ib), ci=inv(c);
    memcpy(cb+(size_t)i*64,c.data(),60); for(int s=0;s<60;s++) cols[(size_t)s*nB+i]=ci[s];
    ini[i]=in|(d<LB?1<<12:0); i++; });
}
struct Job{ u8 s[4]; vector<u8> v, w; };   // bucket (s0=0,s1,s2,s3), allowed fifth stickers and orbit sizes
vector<Job> jobs;
static inline int tw(int s,int k){return s-s%3+(s%3+k)%3;}
void buildJobs(){
  const int n=sym.size(); vector<array<int,5>> from(n),dt(n); vector<int> mir(n);
  for(int h=0;h<n;h++){ Pm hi=inv(sym[h]); mir[h]= tw(sym[h][0],1)==sym[h][1]?1:2;
    for(int i=0;i<5;i++){ int q=hi[T20[i]]; int j=0; while(T20[j]/3!=q/3) j++; from[h][i]=j; dt[h][i]=(q%3-T20[j]%3+3)%3; } }
  // image tuple i = h( s[from] twisted by dt );  weight of the neighbour pair (ring 0, ring 1) = tuple slots 1,2
  auto rel=[&](int a,int b){return (int)rot[toZero[a]][b];};
  vector<int> W(60); for(int r=0;r<60;r++){ W[r]=r; for(int h=0;h<n;h++) if(from[h][1]==2&&from[h][2]==1){
      W[r]=min(r,rel(sym[h][tw(r,dt[h][1])],sym[h][tw(0,dt[h][2])])); } }
  auto key=[&](const int*s)->u64{ const Pm&g=rot[toZero[s[0]]]; u64 k=W[rel(s[1],s[2])]*60+W[rel(s[0],s[1])];
    for(int i=1;i<5;i++) k=k*60+g[s[i]]; return k; };
  u64 orb=0,tot=0;
  for(int a=3;a<60;a++) for(int b=3;b<60;b++) if(b/3!=a/3) for(int c=3;c<60;c++) if(c/3!=a/3&&c/3!=b/3){
    Job J; J.s[0]=0;J.s[1]=a;J.s[2]=b;J.s[3]=c;
    for(int d=3;d<60;d++) if(d/3!=a/3&&d/3!=b/3&&d/3!=c/3){ int s[5]={0,a,b,c,d}; u64 k0=key(s); bool ok=true; int st=0;
      for(int h=0;h<n&&ok;h++){ int q[5]; for(int i=0;i<5;i++) q[i]=sym[h][tw(s[from[h][i]],dt[h][i])]; u64 k=key(q); if(k<k0) ok=false; else if(k==k0) st++; }
      tot++; if(ok){J.v.push_back(d);J.w.push_back(n/st);orb+=n/st;} }
    if(J.v.size()) jobs.push_back(J); }
  size_t nv=0; for(auto&j:jobs) nv+=j.v.size();
  fprintf(stderr,"jobs %zu, five-corner buckets %zu, orbit total %llu of %llu\n",jobs.size(),nv,(unsigned long long)orb,(unsigned long long)tot);
  if(orb!=tot) exit(2);
}
static inline __m128i look16(const u8*c,const u8*im){   // 16 table look-ups in a 60-entry byte table
  __m512i t=_mm512_load_si512(c), x=_mm512_broadcast_i32x4(_mm_loadu_si128((const __m128i*)im));
  const __m512i L=_mm512_set_epi64(0x3030303030303030,0x3030303030303030,0x2020202020202020,0x2020202020202020,0x1010101010101010,0x1010101010101010,0,0);
  x=_mm512_adds_epu8(_mm512_xor_si512(x,L),_mm512_set1_epi8(0x70)); x=_mm512_shuffle_epi8(t,x);
  __m256i y=_mm256_or_si256(_mm512_castsi512_si256(x),_mm512_extracti64x4_epi64(x,1));
  return _mm_or_si128(_mm256_castsi256_si128(y),_mm256_extracti128_si256(y,1));
}
static inline u64 hashv(__m128i r){ unsigned __int128 m=(unsigned __int128)((u64)_mm_cvtsi128_si64(r)^0x9e3779b97f4a7c15ull)*((u64)_mm_extract_epi64(r,1)^0xe7037ed1a0b428dbull); return (u64)m^(u64)(m>>64); }

#ifndef LGCAP
#define LGCAP 27
#endif
const size_t CAP=1ull<<LGCAP, BUD=70000000;       // keys per stream (virtual)
struct Th{ u64*buf[2]; size_t n[2][60]; size_t hi[2][60]={}; vector<u32> ord,cnt; vector<u32> U; u64*bm; u64*bm2; u64 *r1,*l1; bool over=false; };
u64 *keyOut=nullptr;
// Six: also keep only sixth stickers with allow6=0.  Cnt: count per fifth sticker instead of writing keys.
template<bool Six,bool Cnt> void list(Th&t,int sd,const u16*allow,const u16*allow6,u64*cntv=nullptr){   // allow[v]=0 if bucket v wanted else 0x8000
  const Side&S=side[sd]; u64*p[60]; for(int v=0;v<60;v++) p[v]=t.buf[sd]+CAP*v;
  __m512i a0=_mm512_loadu_si512(allow),a1=_mm512_loadu_si512(allow+32), e0=_mm512_loadu_si512(allow6),e1=_mm512_loadu_si512(allow6+32);
  for(u32 q=0;q<nB;q++){ u32 b=t.ord[q]; u32 u=t.U[b]; u32 lo=S.idx[u],hi=S.idx[u+1]; if(lo==hi) continue;
    const u8*c=cb+(size_t)b*64;
    if(q+4<nB) _mm_prefetch((const char*)(cb+(size_t)t.ord[q+4]*64),_MM_HINT_T0);
    // word[u5] = init(b) | allow[cb(u5)]
    __m512i in=_mm512_set1_epi16(ini[b]);
    __m512i c0=_mm512_cvtepu8_epi16(_mm256_load_si256((const __m256i*)c)), d0=_mm512_cvtepu8_epi16(_mm256_load_si256((const __m256i*)(c+32)));
    __m512i w0=_mm512_or_si512(in,_mm512_permutex2var_epi16(a0,c0,a1)), w1=_mm512_or_si512(in,_mm512_permutex2var_epi16(a0,d0,a1));
    __m512i z0=_mm512_permutex2var_epi16(e0,c0,e1), z1=_mm512_permutex2var_epi16(e0,d0,e1);
    for(u32 i=lo;i<hi;i+=32){
      __m512i w=_mm512_permutex2var_epi16(w0,_mm512_loadu_si512(S.u5+i),w1);
      if(Six) w=_mm512_or_si512(w,_mm512_permutex2var_epi16(z0,_mm512_loadu_si512(S.u6+i),z1));
      u32 m=_mm512_testn_epi16_mask(w,_mm512_loadu_si512(S.fb+i));
      if(hi-i<32) m&=(1u<<(hi-i))-1;
      while(m){ u32 e=i+__builtin_ctz(m); m&=m-1; if(Cnt){cntv[c[S.u5[e]]]++; continue;} __m128i r=look16(c,S.im+(size_t)e*16); *p[_mm_extract_epi8(r,0)]++=hashv(r); }
    }
  }
  if(!Cnt) for(int v=0;v<60;v++){ t.hi[sd][v]=max(t.hi[sd][v],(size_t)(p[v]-(t.buf[sd]+CAP*v))); t.n[sd][v]=p[v]-(t.buf[sd]+CAP*v); if(t.n[sd][v]+1>=CAP) t.over=true; }
}
// common keys of L and R
void join(Th&t,u64*L,size_t nl,u64*R,size_t nr,vector<u64>&out){
  int lg=20; while(lg<30&&(1ull<<lg)<nl*12) lg++;
  memset(t.bm,0,(1ull<<lg)/8); for(size_t i=0;i<nl;i++){u64 h=L[i]>>(64-lg); t.bm[h>>6]|=1ull<<(h&63);}
  size_t a=0; for(size_t i=0;i<nr;i++){u64 h=R[i]>>(64-lg); t.r1[a]=R[i]; a+=t.bm[h>>6]>>(h&63)&1;}
  int l2=16; while(l2<30&&(1ull<<l2)<a*16) l2++;
  u64 mk=(1ull<<l2)-1; memset(t.bm2,0,(1ull<<l2)/8); for(size_t i=0;i<a;i++){u64 h=t.r1[i]&mk; t.bm2[h>>6]|=1ull<<(h&63);}
  size_t b=0; for(size_t i=0;i<nl;i++){u64 h=L[i]&mk; t.l1[b]=L[i]; b+=t.bm2[h>>6]>>(h&63)&1;}
  memset(t.bm2,0,(1ull<<l2)/8); for(size_t i=0;i<b;i++){u64 h=t.l1[i]&mk; t.bm2[h>>6]|=1ull<<(h&63);}
  size_t a2=0; for(size_t i=0;i<a;i++){u64 h=t.r1[i]&mk; t.r1[a2]=t.r1[i]; a2+=t.bm2[h>>6]>>(h&63)&1;}
  sort(t.r1,t.r1+a2); sort(t.l1,t.l1+b);
  set_intersection(t.l1,t.l1+b,t.r1,t.r1+a2,back_inserter(out));
  out.erase(unique(out.begin(),out.end()),out.end());
}
atomic<u64> tS{0},tL{0},tJ{0},tM{0};
static inline u64 now(){return __rdtsc();}
struct Res{ u64 wh=0,wl=0,wr=0,nl=0,nr=0; int ctl=0; vector<pair<int,u64>> hit; };
Res run(Th&t,const Job&J){
  u64 q0=now(); Res R; const u8*c1=cols+(size_t)J.s[1]*nB,*c2=cols+(size_t)J.s[2]*nB,*c3=cols+(size_t)J.s[3]*nB;
  fill(t.cnt.begin(),t.cnt.end(),0);
  for(u32 i=0;i<nB;i++){u32 u=uid(c1[i],c2[i],c3[i]); t.U[i]=u; t.cnt[u+1]++;}
  for(int i=0;i<NU;i++) t.cnt[i+1]+=t.cnt[i];
  for(u32 i=0;i<nB;i++) t.ord[t.cnt[t.U[i]]++]=i;
  u64 pairs=0; for(int sd=0;sd<2;sd++){ const u32*x=side[sd].idx; u64 q=0; u32 prev=0; for(int i=0;i<NU;i++){ q+=(u64)(t.cnt[i]-prev)*(x[i+1]-x[i]); prev=t.cnt[i]; } pairs=max(pairs,q); }
  tS+=now()-q0;
  u16 allow[64],al6[64]; u64 cv[60]; size_t nv=J.v.size(); vector<u64> w(60,0);
  auto setv=[&](size_t a,size_t b){ for(auto&x:allow) x=0x8000; for(size_t k=a;k<b;k++) allow[J.v[k]]=0; };
  if(pairs*0.42*nv/48>BUD/1.5){ setv(0,nv); memset(cv,0,sizeof cv); for(int sd=0;sd<2;sd++){ u64 c1[60]={}; list<false,true>(t,sd,allow,allow,c1); for(int v=0;v<60;v++) w[v]=max(w[v],c1[v]); } }
  for(size_t a=0;a<nv;){ size_t b=a+1; u64 sum=w[J.v[a]]; while(b<nv&&sum+w[J.v[b]]<=BUD) sum+=w[J.v[b++]];
    int parts=1; while(sum/parts>BUD/2&&sum>BUD) parts++; parts=min(parts,20); setv(a,b);
    for(int pt=0;pt<parts;pt++){
      for(int i=0;i<64;i++) al6[i]=(i/3)%parts==pt?0:0x8000;
      size_t h=0; for(auto&y:t.hi) for(size_t z:y) h+=z;
      if(h>BUD*3/2){ for(auto*q:t.buf) madvise(q,CAP*60*8,MADV_DONTNEED); memset(t.hi,0,sizeof t.hi); tM++; }
      u64 q1=now();
      if(parts==1){ list<false,false>(t,0,allow,al6); if(!t.over) list<false,false>(t,1,allow,al6);} else { list<true,false>(t,0,allow,al6); if(!t.over) list<true,false>(t,1,allow,al6);}
      u64 q2=now(); tL+=q2-q1; if(t.over) return R;
      for(size_t k=a;k<b;k++){ int v=J.v[k]; u64*L=t.buf[0]+CAP*v,*Q=t.buf[1]+CAP*v; size_t nl=t.n[0][v],nr=t.n[1][v];
        R.nl+=nl;R.nr+=nr;R.wl+=nl*J.w[k];R.wr+=nr*J.w[k];
        u64 ck=0x123456789abcdef1ull*(k+1)^((u64)J.s[1]<<40)^((u64)J.s[2]<<20)^J.s[3];    // control key put on both sides; the join must report it
        L[nl]=ck;Q[nr]=ck; vector<u64> o; join(t,L,nl+1,Q,nr+1,o); int ct=0;
        for(u64 h:o) if(h==ck) ct++; else {R.hit.push_back({v,h});R.wh+=J.w[k];} if(ct!=1){fprintf(stderr,"CONTROL FAILED\n");exit(5);} R.ctl++; } tJ+=now()-q2; }
    a=b; }
  return R;
}
// slow scalar listing of the words behind one key, for checking a hit
void explain(const Job&J,int v,u64 key){
  for(int sd=0;sd<2;sd++){ vector<string> seen; const Side&S=side[sd];
    for(u32 b=0;b<nB;b++){ u32 u=uid(cols[(size_t)J.s[1]*nB+b],cols[(size_t)J.s[2]*nB+b],cols[(size_t)J.s[3]*nB+b]);
      for(u32 e=S.idx[u];e<S.idx[u+1];e++){ u8 r[16]; for(int j=0;j<16;j++) r[j]=cb[(size_t)b*64+S.im[(size_t)e*16+j]];
        if(r[0]!=v||hashv(_mm_loadu_si128((__m128i*)r))!=key) continue; string z; for(int j=0;j<16;j++) z+=to_string(r[j])+" "; seen.push_back(z);} }
    sort(seen.begin(),seen.end()); seen.erase(unique(seen.begin(),seen.end()),seen.end());
    for(auto&z:seen) printf("  side %d state %s\n",sd,z.c_str()); }
}
int main(int c,char**a){   // join geom LA LB log threads maxjobs|plant [seconds]
  FILE*f=fopen(a[1],"r"); auto rd=[&]{int x; if(fscanf(f,"%d",&x)!=1) exit(4); return x;}; auto rp=[&](Pm&p){for(int i=0;i<60;i++)p[i]=rd();};
  for(int i=0;i<60;i++){rp(rot[i]);for(int j=0;j<12;j++)rotf[i][j]=rd();} for(auto&r:com)for(int&x:r)x=rd(); for(auto&m:mv)rp(m); rp(Z); for(int&x:T20)x=rd();
  sym.resize(rd()); for(auto&s:sym)rp(s);
  for(int i=0;i<60;i++) toZero[(int)inv(rot[i])[0]]=i;
  LA=atoi(a[2]);LB=atoi(a[3]); int nt=atoi(a[5]); bool plant=!strcmp(a[6],"plant"); double lim=c>7?atof(a[7]):1e18;
  Pm Zi=inv(Z); int T2[20]; for(int i=0;i<20;i++) T2[i]=Zi[T20[i]];
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  thread q1([&]{buildSide(side[0],T20);}),q2([&]{buildSide(side[1],T2);}); buildB(); q1.join();q2.join();
  fprintf(stderr,"a-words %u, b-words %u, %.0fs\n",side[0].n,nB,el());
  if(plant){ Pm x; rp(x); const Pm&g=rot[toZero[x[T20[0]]]]; Job J; for(int i=0;i<4;i++)J.s[i]=g[x[T20[i]]]; J.v={g[x[T20[4]]]};J.w={1}; jobs.push_back(J);
    printf("planted state"); for(int j=0;j<16;j++) printf(" %d",g[x[T20[4+j]]]); puts(""); }
  else buildJobs();
  set<string> done; if(FILE*l=fopen(a[4],"r")){char b[4096]; while(fgets(b,4096,l)){int x,y,z; if(strchr(b,'\n')&&sscanf(b,"job %d %d %d",&x,&y,&z)==3) done.insert(to_string(uid(x,y,z)));} fclose(l);}
  FILE*lg=fopen(a[4],"a"); mutex mu; int ex=0; atomic<size_t> nx{0}; size_t maxj=plant?1:strtoull(a[6],0,10); atomic<size_t> did{0}; atomic<u64> keys{0};
  // fixed shuffled order, so partial timing is representative
  vector<u32> od(jobs.size()); for(u32 i=0;i<od.size();i++)od[i]=i; u64 rs=88172645463325252ull; for(size_t i=od.size();i>1;i--){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;swap(od[i-1],od[rs%i]);}
  double t1=el(); vector<thread> th;
  for(int k=0;k<nt;k++) th.emplace_back([&]{ Th t; for(auto&b:t.buf) b=(u64*)big(CAP*60*8); t.ord.resize(nB);t.U.resize(nB);t.cnt.resize(NU+1); t.r1=(u64*)big(CAP*8);t.l1=(u64*)big(CAP*8); t.bm=(u64*)big(1<<27);t.bm2=(u64*)big(1<<27);
    for(;;){ size_t i=nx++; if(i>=jobs.size()||el()-t1>lim) break; const Job&J=jobs[od[i]]; if(done.count(to_string(uid(J.s[1],J.s[2],J.s[3])))) continue; if(did++>=maxj) break;
      Res R=run(t,J);
      if(t.over){ t.over=false; size_t m=0; for(auto&y:t.n) for(size_t z:y) m=max(m,z); fprintf(stderr,"NOT DONE (stream overflow, %zu keys): job %d %d %d\n",m,J.s[1],J.s[2],J.s[3]); continue; }   // left out of the log, rerun with a larger LGCAP
      keys+=R.nl+R.nr; lock_guard<mutex> g(mu);
      for(auto&h:R.hit){ if(ex<50) printf("HIT %d %d %d / %d key %016llx\n",J.s[1],J.s[2],J.s[3],h.first,(unsigned long long)h.second); if(ex++<3) explain(J,h.first,h.second); fflush(stdout);}
      fprintf(lg,"job %d %d %d fifths %zu left %llu right %llu wleft %llu wright %llu hits %zu whits %llu\n",J.s[1],J.s[2],J.s[3],J.v.size(),(unsigned long long)R.nl,(unsigned long long)R.nr,(unsigned long long)R.wl,(unsigned long long)R.wr,R.hit.size(),(unsigned long long)R.wh); fflush(lg); } });
  for(auto&x:th)x.join();
  fprintf(stderr,"Gcycles setup %.1f list %.1f join %.1f drops %llu\n",tS/1e9,tL/1e9,tJ/1e9,(unsigned long long)tM.load());
  fprintf(stderr,"keys %llu in %.1fs\n",(unsigned long long)keys.load(),el()-t1);
}
