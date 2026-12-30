// mm: is there a middle element v with v = (cost 5)(cost <=7) from solved and v = (cost 4)(cost <=7) p ?  Covers every solution of cost 9 to 23.
// Middle elements are split into classes by where five corners sit (up to whole rotation). In one class, for each outer factor a the inner factors
// are exactly one bucket of a table keyed by the five corners, so every product in the class is listed and none is searched for.
// usage: mm pos "c1 .. c5" run out first last stride | mm pos cls plant seed count cost | mm pos cls info
#include "com.h"
typedef __m512i Z;
struct Tab{u8*d;u32*off;size_t n;};
static u8*big(size_t n){void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);CHECK(p!=MAP_FAILED);madvise(p,n,MADV_HUGEPAGE);return(u8*)p;}
// rows: normalised b*q for every b in ball.bin, bucketed by the class key; inside a bucket the 15 other corners are stored column by column
static void load(Tab&t,const E*q){int f=open("ball.bin",O_RDONLY);CHECK(f>=0);struct stat st;fstat(f,&st);t.n=st.st_size/16;CHECK(t.n==269867489);if(!t.d)t.d=big(t.n*15+4096),t.off=(u32*)big((size_t)(NKEY+1)*4);
 auto each=[&](auto fn){par(t.n,1<<18,[&](size_t a,size_t b){vector<K> v(b-a);size_t w=(b-a)*16,g=0;while(g<w){ssize_t r=pread(f,(char*)v.data()+g,w-g,a*16+g);CHECK(r>0);g+=r;}posix_fadvise(f,a*16,w,POSIX_FADV_DONTNEED);for(K k:v){E e=unE(k);if(q)e=mulE(e,*q);fn(normE(e));}});};
 u32*cnt=t.off;memset(cnt,0,(size_t)(NKEY+1)*4);each([&](const E&e){__atomic_fetch_add(&cnt[keyE(e)+1],1,__ATOMIC_RELAXED);});for(size_t i=1;i<=NKEY;i++)cnt[i]+=cnt[i-1];CHECK(cnt[NKEY]==t.n);
 vector<u32> cur(NKEY,0);each([&](const E&e){u32 k=keyE(e);u32 j=__atomic_fetch_add(&cur[k],1,__ATOMIC_RELAXED);u32 o=t.off[k],n=t.off[k+1]-o;u8*b=t.d+(size_t)o*15;for(int c=0;c<15;c++)b[(size_t)c*n+j]=e[O15[c]];});
 for(size_t k=0;k<NKEY;k++)CHECK(cur[k]==t.off[k+1]-t.off[k]);close(f);}
struct Out{size_t n;u8*row;vector<u8> inv[60];};       // outer factors: exact level, not normalised; row = 64 byte sticker map
static void outer(Out&o,int L){vector<E> tn;for(int g:gens)tn.push_back(tE(g));vector<K> a,b={packE(idE())};for(int d=1;d<=L;d++){vector<K> n;for(K k:b){E e=unE(k);for(auto&m:tn)n.push_back(packE(mulE(m,e)));}sort(n.begin(),n.end());n.erase(unique(n.begin(),n.end()),n.end());vector<K> c;for(K y:n)if(!binary_search(a.begin(),a.end(),y)&&!binary_search(b.begin(),b.end(),y))c.push_back(y);a.swap(b);b.swap(c);}
 o.n=b.size();o.row=big(o.n*64);for(auto&v:o.inv)v.resize(o.n);for(size_t i=0;i<o.n;i++){E e=unE(b[i]);for(int s=0;s<60;s++){int y=im(e,s);o.row[i*64+s]=y;o.inv[y][i]=s;}}}
static Tab V,U;static Out A5,A4;alignas(64) static u8 SR[60][64];static u8 SF[60][60];static Z IDX[4];
static inline void pack5(const Z*c,Z*o){const Z m=_mm512_set1_epi8((char)0xC0);Z e=c[4];Z b0=_mm512_or_si512(c[0],_mm512_and_si512(_mm512_slli_epi16(e,6),m)),b1=_mm512_or_si512(c[1],_mm512_and_si512(_mm512_slli_epi16(e,4),m)),b2=_mm512_or_si512(c[2],_mm512_and_si512(_mm512_slli_epi16(e,2),m)),b3=c[3];
 Z l=_mm512_unpacklo_epi8(b0,b1),h=_mm512_unpackhi_epi8(b0,b1),l2=_mm512_unpacklo_epi8(b2,b3),h2=_mm512_unpackhi_epi8(b2,b3);o[0]=_mm512_unpacklo_epi16(l,l2);o[1]=_mm512_unpackhi_epi16(l,l2);o[2]=_mm512_unpacklo_epi16(h,h2);o[3]=_mm512_unpackhi_epi16(h,h2);}
static int BD=20;struct Bloom{vector<u32> w;int lg;void init(size_t n,int lo,int hi){lg=lo;while(lg<hi&&(n>>lg)>=BD)lg++;w.assign(1ull<<lg,0);}
 inline void idx(u32 d,u32&i,u32&m)const{u32 h=d*0x9E3779B1u;i=h>>(32-lg);u32 g=(d^(d>>15))*0x85EBCA77u;m=1u<<(g>>27)|1u<<(g>>22&31);}
 inline void add(u32 d){u32 i,m;idx(d,i,m);w[i]|=m;}inline bool has(u32 d)const{u32 i,m;idx(d,i,m);return (w[i]&m)==m;}
 inline __mmask16 test(Z d,__mmask16 k)const{Z h=_mm512_mullo_epi32(d,_mm512_set1_epi32(0x9E3779B1));Z i=_mm512_srl_epi32(h,_mm_cvtsi32_si128(32-lg));Z g=_mm512_mullo_epi32(_mm512_xor_si512(d,_mm512_srli_epi32(d,15)),_mm512_set1_epi32(0x85EBCA77));Z one=_mm512_set1_epi32(1);Z m=_mm512_or_si512(_mm512_sllv_epi32(one,_mm512_srli_epi32(g,27)),_mm512_sllv_epi32(one,_mm512_and_si512(_mm512_srli_epi32(g,22),_mm512_set1_epi32(31))));Z x=_mm512_mask_i32gather_epi32(_mm512_setzero_si512(),k,i,w.data(),4);return _mm512_mask_cmpeq_epi32_mask(k,_mm512_and_si512(x,m),m);}};
static inline u32 pk(const u8*c){u32 e=c[4];return (c[0]|(e<<6&0xC0))|(c[1]|(e<<4&0xC0))<<8|(c[2]|(e<<2&0xC0))<<16|(u32)c[3]<<24;}
static const u32 M1=0xC2B2AE3Du,M2=0x27D4EB2Fu;static inline u32 mixd(u32 p,u32 q){u32 a=p*M1;a^=a>>13;return a*5+q*M2;}
static inline Z mixv(Z p,Z q){Z a=_mm512_mullo_epi32(p,_mm512_set1_epi32(M1));a=_mm512_xor_si512(a,_mm512_srli_epi32(a,13));return _mm512_add_epi32(_mm512_add_epi32(a,_mm512_slli_epi32(a,2)),_mm512_mullo_epi32(q,_mm512_set1_epi32(M2)));}
// visit every (a, bucket) of the class x; fn(a index, table map q, bucket pointer, rows)
template<class F>static u64 scan(const Out&o,const Tab&t,const int*x,F fn,size_t a0=0,size_t a1=~0ull){a1=min(a1,o.n);const u8*c[5];for(int i=0;i<5;i++)c[i]=o.inv[x[i]].data();u64 rows=0;u32 k[256];u8 s[256];
 for(size_t a=a0;a<a1;a+=256){size_t m=min<size_t>(256,a1-a);for(size_t j=0;j<m;j++){s[j]=c[0][a+j];const u8*f=SF[s[j]];k[j]=ckey(f[c[1][a+j]],f[c[2][a+j]],f[c[3][a+j]],f[c[4][a+j]]);_mm_prefetch((const char*)&t.off[k[j]],_MM_HINT_T0);}
  for(size_t j=0;j<m;j++){const char*p=(const char*)t.d+(size_t)t.off[k[j]]*15;for(int l=0;l<4;l++)_mm_prefetch(p+64*l,_MM_HINT_T0);}
  for(size_t j=0;j<m;j++){u32 b=t.off[k[j]],n=t.off[k[j]+1]-b;if(!n)continue;rows+=n;Z q=_mm512_permutexvar_epi8(_mm512_load_si512(SR[s[j]]),_mm512_load_si512(o.row+(a+j)*64));fn(a+j,q,t.d+(size_t)b*15,n);}}
 return rows;}
struct Work{vector<u64> uk,vk,v2;Bloom b1,b2;vector<u64> bm;u64 ur,vr,s1,s2,m;double t1=0,t2=0;};
static inline void cols(Z q,const u8*p,u32 n,u32 j,u32 r,int from,Z*o){__mmask64 k=r>=64?~0ull:(1ull<<r)-1;for(int i=0;i<5;i++)o[i]=_mm512_permutexvar_epi8(_mm512_maskz_loadu_epi8(k,p+(size_t)(from+i)*n+j),q);}
static void rescan(const int*x,const vector<u64>&ms,vector<string>&sol,size_t a0,size_t a1);
static void part(const int*x,Work&w,vector<string>&sol,size_t a0,size_t a1);
static const u64 LIM=30000000;
// the position side is taken in pieces of about LIM rows, so that very large classes fit in memory
static void cls(const int*x,Work&w,vector<string>&sol){u64 ur=0,vr=0,s1=0,s2=0,m=0,acc=0;size_t st=0;const u8*c[5];for(int i=0;i<5;i++)c[i]=A4.inv[x[i]].data();u64 want=0;
 for(size_t a=0;a<A4.n;a++){const u8*f=SF[c[0][a]];u32 k=ckey(f[c[1][a]],f[c[2][a]],f[c[3][a]],f[c[4][a]]);u32 n=U.off[k+1]-U.off[k];acc+=n;want+=n;if(acc>LIM||a+1==A4.n){part(x,w,sol,st,a+1);ur+=w.ur;if(vr)CHECK(vr==w.vr);vr=w.vr;s1+=w.s1;s2+=w.s2;m+=w.m;st=a+1;acc=0;}}
 CHECK(ur==want);w.ur=ur;w.vr=vr;w.s1=s1;w.s2=s2;w.m=m;}
static void part(const int*x,Work&w,vector<string>&sol,size_t a0,size_t a1){
 size_t un=0;double z0=now();if(w.uk.size()<1<<22)w.uk.resize(1<<22);
 w.ur=scan(A4,U,x,[&](size_t,Z q,const u8*p,u32 n){if(un+n+64>w.uk.size())w.uk.resize((un+n)*2);for(u32 j=0;j<n;j+=64){u32 r=min(64u,n-j);Z c[5],d1[4],d2[4],d3[4];cols(q,p,n,j,r,0,c);pack5(c,d1);cols(q,p,n,j,r,5,c);pack5(c,d2);cols(q,p,n,j,r,10,c);pack5(c,d3);Z vr=_mm512_set1_epi32(r);
   for(int i=0;i<4;i++){__mmask16 k=_mm512_cmplt_epu32_mask(IDX[i],vr);if(!k)continue;Z e=mixv(d2[i],d3[i]);Z lo=_mm512_unpacklo_epi32(e,d1[i]),hi=_mm512_unpackhi_epi32(e,d1[i]);
     // lanes 0,1,4,5,.. go to lo, 2,3,6,7,.. to hi
     __mmask8 kl=_pext_u32(k,0x3333),kh=_pext_u32(k,0xCCCC);_mm512_mask_compressstoreu_epi64(&w.uk[un],kl,lo);un+=__builtin_popcount(kl);_mm512_mask_compressstoreu_epi64(&w.uk[un],kh,hi);un+=__builtin_popcount(kh);}}},a0,a1);
 CHECK(un==w.ur);w.b1.init(un,17,24);w.b2.init(un,17,24);for(size_t i=0;i<un;i++){w.b1.add(w.uk[i]>>32);w.b2.add((u32)w.uk[i]);}
 size_t vn=0;double z1=now();if(w.vk.size()<1<<20)w.vk.resize(1<<20);
 w.vr=scan(A5,V,x,[&](size_t,Z q,const u8*p,u32 n){if(vn+n+64>w.vk.size())w.vk.resize((vn+n)*2);for(u32 j=0;j<n;j+=64){u32 r=min(64u,n-j);Z c[5],d1[4];cols(q,p,n,j,r,0,c);pack5(c,d1);Z vr=_mm512_set1_epi32(r);__mmask16 k[4];u32 any=0;for(int i=0;i<4;i++){k[i]=_mm512_cmplt_epu32_mask(IDX[i],vr);if(k[i])k[i]=w.b1.test(d1[i],k[i]);any|=k[i];}
   if(!any)continue;Z d2[4],d3[4];cols(q,p,n,j,r,5,c);pack5(c,d2);cols(q,p,n,j,r,10,c);pack5(c,d3);for(int i=0;i<4;i++)if(k[i]){Z e=mixv(d2[i],d3[i]);Z lo=_mm512_unpacklo_epi32(e,d1[i]),hi=_mm512_unpackhi_epi32(e,d1[i]);__mmask8 kl=_pext_u32(k[i],0x3333),kh=_pext_u32(k[i],0xCCCC);_mm512_mask_compressstoreu_epi64(&w.vk[vn],kl,lo);vn+=__builtin_popcount(kl);_mm512_mask_compressstoreu_epi64(&w.vk[vn],kh,hi);vn+=__builtin_popcount(kh);}}});
 w.s1=vn;w.t1=z1-z0;w.t2=now()-z1;w.v2.clear();for(size_t i=0;i<vn;i++)if(w.b2.has((u32)w.vk[i]))w.v2.push_back(w.vk[i]);w.s2=w.v2.size();w.m=0;if(w.v2.empty())return;
 sort(w.v2.begin(),w.v2.end());w.v2.erase(unique(w.v2.begin(),w.v2.end()),w.v2.end());auto hh=[](u64 k){return k*0x9e3779b97f4a7c15ull>>42;};w.bm.assign((1<<22)/64,0);for(u64 k:w.v2){u64 h=hh(k);w.bm[h>>6]|=1ull<<(h&63);}
 vector<u64> ms;for(size_t i=0;i<un;i++){u64 k=w.uk[i],h=hh(k);if(w.bm[h>>6]>>(h&63)&1&&binary_search(w.v2.begin(),w.v2.end(),k))ms.push_back(k);}
 sort(ms.begin(),ms.end());ms.erase(unique(ms.begin(),ms.end()),ms.end());w.m=ms.size();if(ms.size())rescan(x,ms,sol,a0,a1);}
static void rescan(const int*x,const vector<u64>&ms,vector<string>&sol,size_t a0,size_t a1){map<u64,vector<array<u8,15>>> f[2];
 for(int sd=0;sd<2;sd++)scan(sd?A5:A4,sd?V:U,x,[&](size_t,Z q,const u8*p,u32 n){alignas(64) u8 m[64];_mm512_store_si512(m,q);for(u32 j=0;j<n;j++){array<u8,15> r;for(int i=0;i<15;i++)r[i]=m[p[(size_t)i*n+j]];u64 k=(u64)pk(&r[0])<<32|mixd(pk(&r[5]),pk(&r[10]));if(binary_search(ms.begin(),ms.end(),k))f[sd][k].push_back(r);}},sd?0:a0,sd?~0ull:a1);
 for(u64 k:ms){CHECK(f[0].count(k)&&f[1].count(k));set<array<u8,15>> a(f[0][k].begin(),f[0][k].end());for(auto&r:set<array<u8,15>>(f[1][k].begin(),f[1][k].end()))if(a.count(r)){string s="SOLUTION middle";E e;for(int i=0;i<5;i++)e[C5[i]]=x[i];for(int i=0;i<15;i++)e[O15[i]]=r[i];for(auto y:e)s+=" "+to_string(y);sol.push_back(s);}}}
static u32 classOf(const E&e){return keyE(normE(e));}
static void unkey(u32 k,int*x){x[0]=HH;for(int i=4;i>=1;i--){x[i]=k%60;k/=60;}}
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);loadGeo(av[1],av[2]);string mode=av[3];if(getenv("BD"))BD=atoi(getenv("BD"));for(int i=0;i<4;i++){alignas(64) u32 v[16];for(int j=0;j<16;j++){int L=j/4,e=j%4;v[j]=L*16+(i/2)*8+(i%2)*4+e;}IDX[i]=_mm512_load_si512(v);}
 for(int y=0;y<60;y++){for(int z=0;z<60;z++){SF[y][z]=S[R[y]][z];SR[y][z]=S[Rinv[y]][z];}for(int z=60;z<64;z++)SR[y][z]=60;}
 // classes up to the symmetries that fix p
 for(int g:Gs){for(int c:C5)CHECK(find(C5,C5+5,S[g][3*c]/3)!=C5+5);for(int s=0;s<60;s++)CHECK(P[S[g][s]]==S[g][P[s]]);}
 vector<pair<u32,int>> rep;u64 W=0;{vector<array<int,60>> gi;for(int g:Gs){array<int,60> a;for(int s=0;s<60;s++)a[S[g][s]]=s;gi.push_back(a);}int x[5];for(u32 k=0;k<NKEY;k++){unkey(k,x);bool ok=true;for(int i=0;i<5;i++)for(int j=0;j<i;j++)ok&=x[i]/3!=x[j]/3;if(!ok)continue;W++;if(mode=="plant")continue;set<u32> o;for(size_t q=0;q<Gs.size();q++){int y[5];for(int i=0;i<5;i++){int s=gi[q][3*C5[i]];int j=find(C5,C5+5,s/3)-C5;int im_=x[j]/3*3+(x[j]%3+s%3)%3;y[i]=S[Gs[q]][im_];}const u8*f=SF[y[0]];o.insert(ckey(f[y[1]],f[y[2]],f[y[3]],f[y[4]]));}if(*o.begin()==k)rep.push_back({k,(int)o.size()});CHECK(o.count(k));}}
 u64 ws=0;for(auto&r:rep)ws+=r.second;printf("classes %lu, up to symmetry %zu, weights add to %lu\n",W,rep.size(),ws);CHECK(W==7534944);if(mode!="plant")CHECK(ws==W);
 mt19937_64 rg(12345);shuffle(rep.begin(),rep.end(),rg);
 outer(A5,5);outer(A4,4);printf("outer %zu %zu t=%.0f\n",A5.n,A4.n,now());CHECK(A5.n==1280160&&A4.n==90144);
 if(mode=="info"){E p=pE();load(U,&p);vector<u32> h;for(auto&r:rep)h.push_back(U.off[r.first+1]-U.off[r.first]);sort(h.rbegin(),h.rend());printf("largest inner buckets on the position side:");for(int i=0;i<8;i++)printf(" %u",h[i]);puts("");vector<u64> n(rep.size());par(4000,16,[&](size_t a,size_t b){for(size_t i=a;i<b;i++){int x[5];unkey(rep[i].first,x);n[i]=scan(A4,U,x,[](size_t,Z,const u8*,u32){});}});n.resize(4000);sort(n.rbegin(),n.rend());u64 s=0;for(auto y:n)s+=y;printf("rows per class, position side: mean %lu, largest of 4000: %lu %lu %lu\n",s/4000,n[0],n[1],n[40]);return 0;}
 load(V,0);printf("solved side loaded t=%.0f\n",now());
 if(mode=="plant"){int seed=atoi(av[4]),cnt=atoi(av[5]),L=atoi(av[6]);mt19937_64 r(seed);int good=0,tot=0;for(int q=0;q<cnt;q++){vector<int> m;for(int i=0;i<L;i++)m.push_back(gens[r()%24]);E p=idE();vector<E> pre={p};for(int t:m)p=mulE(tE(t),p),pre.push_back(p);load(U,&p);
   for(int k=max(5,L-11);k<=min(12,L-4);k++){E v=normE(pre[k]);int x[5];for(int i=0;i<5;i++)x[i]=v[C5[i]];Work w;vector<string> sol;double t0=now();cls(x,w,sol);string want="SOLUTION middle";for(auto y:v)want+=" "+to_string(y);bool ok=find(sol.begin(),sol.end(),want)!=sol.end();tot++;good+=ok;printf("plant %d cost %d split %d: found %d, solutions in class %zu, rows %lu %lu, %.2f s\n",q,L,k,ok,sol.size(),w.ur,w.vr,now()-t0);}}printf("PLANTED %d of %d found\n",good,tot);return 0;}
 if(mode=="time"){E p=pE();load(U,&p);system("grep AnonHuge /proc/meminfo");for(int th:{1,4})for(int b:{4,8,16,32,64}){BD=b;double t0=now();atomic<u64> r{0},tu{0},tv{0};vector<thread> t;for(int h=0;h<th;h++)t.emplace_back([&,h]{static thread_local Work w;vector<string> sol;for(int i=0;i<24;i++){int x[5];unkey(rep[1000+h*100+i].first,x);cls(x,w,sol);r+=w.vr;tu+=(u64)(w.t1*1e6);tv+=(u64)(w.t2*1e6);}});for(auto&x:t)x.join();double e=now()-t0;printf("threads %d BD %d: %.3f s per class per thread, position side %.3f, solved side %.3f, %.2f ns per row\n",th,b,e/24,tu/1e6/24/th,tv/1e6/24/th,e*th/r*1e9);}return 0;}
 CHECK(mode=="run");string out=av[4];size_t U0=atoll(av[5]),U1=atoll(av[6]);const size_t US=64;size_t nu=(rep.size()+US-1)/US;U1=min(U1,nu);double lim=ac>7?atof(av[7]):1e18;
 set<size_t> done;{ifstream f(out);string l;while(getline(f,l)){istringstream s(l);string a;size_t u;s>>a>>u;if(a=="unit"&&l.size()>3&&l.substr(l.size()-2)=="OK")done.insert(u);}}printf("units %zu, asked %zu to %zu, already done %zu\n",nu,U0,U1,done.size());
 E p=pE();load(U,&p);printf("position side loaded t=%.0f\n",now());vector<size_t> todo;for(size_t u=U0;u<U1;u++)if(!done.count(u))todo.push_back(u);mutex mu;FILE*fo=fopen(out.c_str(),"a");CHECK(fo);double t1=now();atomic<size_t> nd{0};
 par(todo.size(),1,[&](size_t a,size_t){if(now()>lim)return;static thread_local Work w;size_t u=todo[a];u64 wt_=0,ur=0,vr=0,s1=0,s2=0,m=0,nc=0;vector<string> sol;double t0=now();for(size_t i=u*US;i<min(rep.size(),(u+1)*US);i++){int x[5];unkey(rep[i].first,x);cls(x,w,sol);u64 o=rep[i].second;nc++;wt_+=o;ur+=o*w.ur;vr+=o*w.vr;s1+=w.s1;s2+=w.s2;m+=w.m;}
  lock_guard<mutex> l(mu);for(auto&s:sol){fprintf(fo,"%s\n",s.c_str());printf("%s\n",s.c_str());}fprintf(fo,"unit %zu classes %lu weight %lu rows %lu %lu pass %lu %lu keymatch %lu solutions %zu time %.1f OK\n",u,nc,wt_,ur,vr,s1,s2,m,sol.size(),now()-t0);fflush(fo);if(++nd%200==0)printf("%zu of %zu units, %.0f s\n",nd.load(),todo.size(),now()-t1);});
 printf("finished %zu of %zu units, %.0f s\n%s\n",nd.load(),todo.size(),now()-t1,nd==todo.size()?"DONE":"STOPPED");}
