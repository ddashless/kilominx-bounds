// Last removal step for 25, done in full with separate code. Input: the stage 1 cosets outside my table T10 (S/L0.bin).
// Each is walked down 10 > 9 > 8 > 7 > 6 with my own level tables; at level 6 a stored element (S/l6.bin) gives a 10-turn element h of the coset.
// Two such elements with h1^-1 h2 outside B B^-1 make the coset safe (every position in it has length <= 25).
// modes: x T10 outdir | f D7 filterfile | d D9 D8 filter l6 hard65 outdir NY batch maxbatches in... | j list out(8 bytes, for reg25) | c listA listB(8 byte format)
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <mutex>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;typedef array<int,60> P60;
static P60 T[48],SY[120];static int FL[120],CF[20][3];
static const size_t ROWS=54ull*51*48*45*42;static const size_t CB=ROWS*5+64;static const u64 M39=(1ull<<39)-1,M54=(1ull<<54)-1;
struct Op{int src,g;bool same,fastlast;int pi[6];u8 f[6][64];};
static inline u64 rd(const u8*p,size_t r){u64 v;memcpy(&v,p+5*r,8);return v&M39;}
#define CHECK(x) do{if(!(x)){printf("CHECK FAILED line %d: %s\n",__LINE__,#x);fflush(stdout);_exit(3);}}while(0)
typedef array<u8,20> E;static inline int im(const E&g,int s){int y=g[s/3];return y/3*3+(y+s%3)%3;}
static inline E mul(const E&a,const E&b){E r;for(int c=0;c<20;c++)r[c]=im(a,b[c]);return r;}
static inline E inv(const E&a){E r;for(int c=0;c<20;c++)r[a[c]/3]=3*c+(3-a[c]%3)%3;return r;}
struct R6{u64 key;E g;u8 safe,pad[3];};static_assert(sizeof(R6)==32);
static const int SH[6]={30,24,18,12,6,0};
// state = chunk<<36 | six 6-bit local places. linear index inside a chunk = row*39+bit
static inline u64 lin(u64 s){u64 V=M54,r=0;static const int BB[6]={54,51,48,45,42,39};for(int j=0;j<6;j++){int t=s>>SH[j]&63;r=r*BB[j]+__builtin_popcountll(V&((1ull<<t)-1));V&=~(7ull<<t/3*3);}return r;}
static inline u64 unlin(u64 r){int d[6];static const int BB[6]={54,51,48,45,42,39};for(int j=5;j>=0;j--)d[j]=r%BB[j],r/=BB[j];u64 V=M54,s=0;for(int j=0;j<6;j++){int t=__builtin_ctzll(_pdep_u64(1ull<<d[j],V));V&=~(7ull<<t/3*3);s=s<<6|t;}return s;}
struct Fop{u64 t[6][64];int src,m;};
static inline u64 ap(const Fop&o,u64 s){return o.t[0][s>>30&63]|o.t[1][s>>24&63]|o.t[2][s>>18&63]|o.t[3][s>>12&63]|o.t[4][s>>6&63]|o.t[5][s&63];}
static inline u64 mix(u64 k){k*=0x9e3779b97f4a7c15ull;k^=k>>32;k*=0xd6e8feb86659fd93ull;return k^k>>32;}
int main(int ac,char**av){setlinebuf(stdout);string mode=av[1];const int TH=4;
#include "core.inc"
 vector<vector<Fop>> F(NC);for(int c=0;c<NC;c++)for(int m=0;m<48;m++){Op&o=ops[c][m];Fop f;f.src=o.src;f.m=m;memset(f.t,0,sizeof f.t);for(int i=0;i<6;i++)for(int l=0;l<54;l++)f.t[i][l]=(u64)o.f[i][l]<<SH[o.pi[i]]|(i?0:(u64)o.src<<36);F[c].push_back(f);}
 // symmetries that keep a chunk
 vector<vector<Fop>> ST(NC);for(int c=0;c<NC;c++){int L[60],iv[54];toL(qs[c],L);for(int x=0;x<60;x++)if(L[x]>=0)iv[L[x]]=x;for(int g:sg){Fop f;memset(f.t,0,sizeof f.t);f.src=c;f.m=g;bool ok=true,idt=true;for(int l=0;l<54&&ok;l++){St s;s[0]=H;s[1]=qs[c];for(int i=2;i<8;i++)s[i]=iv[l];St z=conj(s,g);if(z[1]!=qs[c]){ok=false;break;}for(int i=2;i<8;i++){int y=slot[SY[g][3*cub[i]]/3];CHECK(y>=2&&L[z[y]]>=0);f.t[i-2][l]=(u64)L[z[y]]<<SH[y-2]|(i>2?0:(u64)c<<36);idt&=y==i&&L[z[y]]==l;}}if(ok&&!idt)ST[c].push_back(f);}CHECK((int)(ST[c].size()+1)*w[c]==4);}
 auto cln=[&](u64 s){int c=s>>36;u64 b=lin(s);for(auto&f:ST[c])b=min(b,lin(ap(f,s)));return (u64)c<<34|b;}; // lin < 2^34 checked below
 CHECK(ROWS*39<(1ull<<34));
 auto orb=[&](u64 s){int c=s>>36;set<u64> z{lin(s)};for(auto&f:ST[c])z.insert(lin(ap(f,s)));return (u64)w[c]*z.size();};
 {mt19937_64 r(1);for(int q=0;q<200000;q++){u64 x=r()%(ROWS*39);CHECK(lin(unlin(x))==x);int c=r()%NC;u64 s=(u64)c<<36|unlin(x);Op&o=ops[c][r()%48];/*agree with the row numbering of the table program*/int t[6];for(int i=0;i<6;i++)t[i]=s>>SH[i]&63;u64 z=lin(s);CHECK(z/39==rowidx(t)&&z%39==(u64)__builtin_popcountll(valid(t)&((1ull<<t[5])-1)));(void)o;}}
 auto load=[&](int fd,u8*x,int c){vector<thread> th;for(int k=0;k<4;k++)th.emplace_back([&,k]{size_t a=CB/4*k,e=k==3?CB:CB/4*(k+1);while(a<e){ssize_t g=pread(fd,x+a,min<size_t>(e-a,8<<20),c*CB+a);if(g<=0)abort();a+=g;}});for(auto&t:th)t.join();posix_fadvise(fd,c*CB,CB,POSIX_FADV_DONTNEED);};
 auto big=[&](size_t n){void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);CHECK(p!=MAP_FAILED);madvise(p,n,MADV_HUGEPAGE);return (u8*)p;};
 if(mode=="x"||mode=="f"){int fd=open(av[2],O_RDONLY);CHECK(fd>=0);u8*C=big(CB+4096);u64 tot=0,cls=0,set_=0;const size_t FB=(1ull<<34)/512;u64*FI=mode=="f"?(u64*)big(1ull<<31):0;
  for(int c=0;c<NC;c++){load(fd,C,c);atomic<u64> a1{0},a2{0},a3{0};vector<thread> th;for(int k=0;k<TH;k++)th.emplace_back([&,k]{size_t r0=ROWS/TH*k,r1=k==TH-1?ROWS:ROWS/TH*(k+1);FILE*f=0;if(!FI)f=fopen((string(av[3])+"/x."+to_string(c)+"."+to_string(k)).c_str(),"wb");vector<u8> o;u64 last=r0*39,n=0,wt=0,sb=0;
     for(size_t r=r0;r<r1;r++){u64 v=rd(C,r);if(!FI)v=~v&M39;while(v){int b=__builtin_ctzll(v);v&=v-1;sb++;u64 L=r*39+b;u64 s=0;if(ST[c].size()){s=(u64)c<<36|unlin(L);if((cln(s)&((1ull<<34)-1))!=L)continue;wt+=orb(s);}else wt+=w[c];n++;
        if(FI){u64 h=mix((u64)c<<34|L);u64*B=FI+(h>>40)%(FB)*8;u64 e=h;for(int j=0;j<5;j++){__atomic_fetch_or(&B[e&7],1ull<<(e>>3&63),__ATOMIC_RELAXED);e=e>>9;if(j==3)e=mix(h+1);}}
        else{u64 g=L-last;last=L;while(g>=128)o.push_back(g&127|128),g>>=7;o.push_back(g);if(o.size()>1<<20){CHECK(fwrite(o.data(),1,o.size(),f)==o.size());o.clear();}}}}
     if(f){CHECK(fwrite(o.data(),1,o.size(),f)==o.size());CHECK(!fclose(f));}a1+=n;a2+=wt;a3+=sb;});for(auto&t:th)t.join();cls+=a1;tot+=a2;set_+=a3;printf("chunk %d classes %lu cosets %lu t=%.0f\n",c,a1.load(),a2.load(),now()-t0);}
  if(FI){FILE*f=fopen(av[3],"wb");CHECK(fwrite(FI,1,1ull<<31,f)==1ull<<31);CHECK(!fclose(f));}
  printf("ALL %s: classes %lu, cosets %lu, entries %lu\n",mode=="f"?"within level 7":"outside T10",cls,tot,set_);return 0;}
 vector<int> so;for(int c=0;c<20;c++)if(has(c,0)||has(c,1))so.push_back(c);
 map<int,int> cid;for(int c=0;c<NC;c++)cid[qs[c]]=c;vector<array<int,60>> Ls(NC),Li(NC);for(int c=0;c<NC;c++){toL(qs[c],Ls[c].data());for(int x=0;x<60;x++)if(Ls[c][x]>=0)Li[c][Ls[c][x]]=x;}
 auto phys=[&](u64 s){St z;int c=s>>36;z[0]=H;z[1]=qs[c];for(int i=0;i<6;i++)z[i+2]=Li[c][s>>SH[i]&63];return z;};
 auto topack=[&](St z){/*any physical state, to a stored chunk*/z=norm(z);for(int g:sg){St o=conj(z,g);auto it=cid.find(o[1]);if(it==cid.end())continue;u64 s=it->second;for(int i=0;i<6;i++)s=s<<6|Ls[it->second][o[i+2]];return s;}abort();};
 auto readall=[](const char*n){vector<u64> v;FILE*f=fopen(n,"rb");CHECK(f);u64 b[4096];size_t k;while((k=fread(b,8,4096,f)))v.insert(v.end(),b,b+k);fclose(f);return v;};
 if(mode=="j"){FILE*f=fopen(av[ac-1],"wb");u64 n=0,wt=0;for(int q=2;q<ac-1;q++)for(u64 s:readall(av[q])){St z=phys(s);u8 b[8];for(int i=0;i<8;i++)b[i]=z[slot[so[i]]];fwrite(b,1,8,f);n++;wt+=orb(s);}CHECK(!fclose(f));printf("classes %lu cosets %lu\n",n,wt);return 0;}
 if(mode=="c"){auto rdl=[&](const char*n){vector<u64> v;for(u64 k:readall(n)){St z;for(int i=0;i<8;i++)z[slot[so[i]]]=k>>8*i&255;v.push_back(cln(topack(z)));}sort(v.begin(),v.end());size_t a=v.size();v.erase(unique(v.begin(),v.end()),v.end());printf("%s: %zu, distinct %zu\n",n,a,v.size());return v;};auto A=rdl(av[2]),B=rdl(av[3]);vector<u64> z;set_intersection(A.begin(),A.end(),B.begin(),B.end(),back_inserter(z));printf("common %zu, only first %zu, only second %zu\n",z.size(),A.size()-z.size(),B.size()-z.size());return 0;}
 CHECK(mode=="d");
 int f9=open(av[2],O_RDONLY),f8=open(av[3],O_RDONLY);CHECK(f9>=0&&f8>=0);const int NY=atoi(av[8]);const size_t NB=atof(av[9]);const int MB=atoi(av[10]);string od=av[7];
 // B, Q as in rem8
 E id;for(int c=0;c<20;c++)id[c]=3*c;static int SI[120][60];for(int s=0;s<120;s++)for(int x=0;x<60;x++)SI[s][SY[s][x]]=x;auto cj=[&](const E&g,int s){E r;for(int c=0;c<20;c++)r[c]=SY[s][im(g,SI[s][3*c])];return r;};
 auto full=[&](const E&g){unsigned __int128 k=0;for(int c=0;c<20;c++)k=k*60+g[c];return k;};
 E tn[48];for(int t=0;t<48;t++)for(int c=0;c<20;c++)tn[t][c]=T[t][3*c];int ti[48];for(int t=0;t<48;t++){ti[t]=-1;for(int u=0;u<48;u++)if(mul(tn[u],tn[t])==id)ti[t]=u;CHECK(ti[t]>=0);}
 vector<int> K;for(int f=0;f<12;f++){bool ok=true;for(int c:so)if(has(c,f))ok=false;if(ok)K.push_back(f);}CHECK(K.size()==4);auto adj=[&](int a,int b){int k=0;for(int c=0;c<20;c++)k+=has(c,a)&&has(c,b);return a!=b&&k==2;};vector<int> hub;for(int f:K){int k=0;for(int g:K)k+=adj(f,g);if(k==3)hub.push_back(f);}CHECK(hub.size()==2);
 int nw[20];fill(nw,nw+20,-1);int k0=0;for(int c=0;c<20;c++)if(has(c,hub[0])||has(c,hub[1]))nw[c]=k0++;for(int c=0;c<20;c++)if(nw[c]<0&&!has(c,0)&&!has(c,1))nw[c]=k0++;CHECK(k0==12);int on[12];for(int c=0;c<20;c++)if(nw[c]>=0)on[nw[c]]=c;
 vector<E> B;{ifstream f(av[6]);int x;vector<int> v;while(f>>x)v.push_back(x);CHECK(v.size()==65*36);for(size_t i=0;i<v.size();i+=36){E g=id;for(int n=0;n<12;n++){int y=v[i+3*n];g[on[n]]=3*on[y/3]+y%3;}for(int s:sg){B.push_back(cj(g,s));B.push_back(inv(cj(g,s)));}}sort(B.begin(),B.end());B.erase(unique(B.begin(),B.end()),B.end());}CHECK(B.size()==288);
 typedef unsigned __int128 u128;vector<u128> Q;for(auto&a:B)for(auto&b:B)Q.push_back(full(mul(a,inv(b))));sort(Q.begin(),Q.end());Q.erase(unique(Q.begin(),Q.end()),Q.end());vector<u32> qb(1<<21);for(auto q:Q){u64 h=(u64)(q^(q>>64))*0x9e3779b97f4a7c15ull>>38;qb[h>>5]|=1u<<(h&31);}
 auto inQ=[&](const E&a,const E&b){u128 q=full(mul(inv(a),b));u64 h=(u64)(q^(q>>64))*0x9e3779b97f4a7c15ull>>38;return (qb[h>>5]>>(h&31)&1)&&binary_search(Q.begin(),Q.end(),q);};
 // filter for level <= 7
 const size_t FB=(1ull<<34)/512;u64*FI=(u64*)big(1ull<<31);{int f=open(av[4],O_RDONLY);CHECK(f>=0);for(size_t x=0;x<1ull<<31;){ssize_t g=read(f,(u8*)FI+x,1<<30);CHECK(g>0);x+=g;}close(f);}
 auto fblk=[&](u64 h){return FI+(h>>40)%FB*8;};auto ftest=[&](u64 h){u64*b=fblk(h);u64 e=h;for(int j=0;j<5;j++){if(!(b[e&7]>>(e>>3&63)&1))return false;e>>=9;if(j==3)e=mix(h+1);}return true;};
 // level 6 elements by normalised key
 vector<E> G;vector<u64> KY;{FILE*f=fopen(av[5],"rb");CHECK(f);vector<R6> b(1<<20);size_t n;while((n=fread(b.data(),32,b.size(),f)))for(size_t i=0;i<n;i++)if(!b[i].safe)G.push_back(b[i].g);fclose(f);}
 KY.resize(G.size());par(G.size(),1<<14,[&](size_t a,size_t b){for(size_t i=a;i<b;i++){St z;for(int j=0;j<8;j++)z[j]=G[i][cub[j]];KY[i]=cln(topack(z));}});
 const size_t HM=(1u<<27)-1;vector<u32> HT(HM+1,~0u);u64 dup=0;for(size_t i=0;i<KY.size();i++){size_t h=mix(KY[i])&HM;while(HT[h]!=~0u&&KY[HT[h]]!=KY[i])h=(h+1)&HM;if(HT[h]==~0u)HT[h]=i;else dup++;}printf("level 6 elements %zu, same class twice %lu, t=%.0f\n",G.size(),dup,now()-t0);
 auto find6=[&](u64 k)->long{size_t h=mix(k)&HM;while(HT[h]!=~0u){if(KY[HT[h]]==k)return HT[h];h=(h+1)&HM;}return -1;};
 static int rot[60][60];memset(rot,-1,sizeof rot);for(int r=0;r<120;r++)if(!FL[r])for(int x=0;x<60;x++){CHECK(rot[x][SY[r][x]]<0);rot[x][SY[r][x]]=r;}
 auto turnR=[&](const E&g,int r){E o;for(int c=0;c<20;c++)o[c]=SY[r][g[c]];return o;};
 int sinv[120];for(int g:sg)for(int h:sg){bool ok=true;for(int x=0;x<60;x++)ok&=SY[h][SY[g][x]]==x;if(ok)sinv[g]=h;}
 auto match=[&](const E&h,const St&z){for(int i=0;i<8;i++)if(h[cub[i]]!=z[i])return false;return true;};
 // element for a level 6 state from the stored representative
 auto elem6=[&](u64 s,long ix){St z=phys(s);for(int g:sg){E h=cj(G[ix],g);h=turnR(h,rot[h[cub[0]]][z[0]]);if(match(h,z))return h;}CHECK(!"no frame fits");return id;};
 // h has the images of turn m applied to s (then rotated and reflected by the op); return the element for s
 auto up=[&](u64 s,int m,E h){Op&o=ops[s>>36][m];h=cj(h,sinv[o.g]);h=turnR(h,rot[h[cub[0]]][T[m][H]]);h=mul(tn[ti[m]],h);return h;};
 vector<vector<vector<const Fop*>>> by(NC,vector<vector<const Fop*>>(NC));for(int c=0;c<NC;c++)for(auto&f:F[c])by[c][f.src].push_back(&f);
 // input stream
 int argi=11;FILE*in=0;u64 last=0;int ic=0;bool isx=false;auto next=[&](u64&s)->bool{while(1){if(!in){if(argi>=ac)return false;string n=av[argi++];in=fopen(n.c_str(),"rb");CHECK(in);setvbuf(in,0,_IOFBF,1<<22);size_t p=n.rfind("/x.");isx=p!=string::npos;if(isx){int k;CHECK(sscanf(n.c_str()+p,"/x.%d.%d",&ic,&k)==2);last=ROWS/4*k*39;}}
   if(isx){int ch=getc_unlocked(in);if(ch==EOF){fclose(in);in=0;continue;}u64 g=ch&127;int sft=7;while(ch&128){ch=getc_unlocked(in);CHECK(ch!=EOF);g|=(u64)(ch&127)<<sft;sft+=7;}last+=g;s=(u64)ic<<36|unlin(last);return true;}
   if(fread(&s,8,1,in)==1)return true;fclose(in);in=0;}};
 u64*X=(u64*)big(NB*8);u64*MA=(u64*)big(NB*NY*8);u8*YT=big(NB*NY);u8*bf[2]={big(CB+4096),big(CB+4096)};
 struct Qe{u64 r;u32 i;u8 bit,j,m;};
 auto sweep=[&](int fd,size_t n,bool lev9){load(fd,bf[0],0);for(int s=0;s<NC;s++){const u8*C=bf[s&1];thread pre;if(s+1<NC)pre=thread([&,s]{load(fd,bf[(s+1)&1],s+1);});
    par(n,1<<14,[&](size_t a,size_t b){Qe q[1100];int k=0;auto flush=[&]{for(int z=0;z<k;z++){auto&e=q[z];if(C[e.r]>>e.bit&1)MA[(size_t)e.i*NY+e.j]|=1ull<<e.m;}k=0;};auto add=[&](u64 y,size_t i,int j,int m){u64 L=lin(y);u64 r=L/39,t=L%39;q[k++]={r*5+t/8,(u32)i,(u8)(t&7),(u8)j,(u8)m};_mm_prefetch((const char*)C+r*5+t/8,_MM_HINT_T0);if(k==1024)flush();};
      for(size_t i=a;i<b;i++){u64 x=X[i];if(lev9){for(auto*f:by[x>>36][s])add(ap(*f,x),i,0,f->m);}else for(int j=0;j<NY;j++){int m=YT[i*NY+j];if(m==255)break;u64 y=ap(F[x>>36][m],x);for(auto*f:by[y>>36][s])add(ap(*f,y),i,j,f->m);}}flush();});if(pre.joinable())pre.join();}};
 u64 Tn=0,Tw=0,Tsafe=0,Topen=0,T11=0,T11w=0,Tr=0,Tno=0,Tex=0;bool end=false;
 for(int bn=0;!end&&bn<MB;bn++){string on_=od+"/open."+to_string(bn),o11=od+"/l11."+to_string(bn),lg=od+"/log";size_t n=0;while(n<NB){if(!next(X[n])){end=true;break;}n++;}if(!n)break;
  bool have=false;{ifstream f(lg);string l;while(getline(f,l))have|=l.rfind("batch "+to_string(bn)+" ",0)==0&&l.find(" OK")!=string::npos;}if(have){printf("batch %d already done\n",bn);continue;}
  double t1=now();par(n*NY,1<<20,[&](size_t a,size_t b){memset(MA+a,0,(b-a)*8);});sweep(f9,n,true);double t2=now();
  atomic<u64> n11{0},w11{0},wt{0};vector<u64> L11,LO;mutex mu;par(n,1<<16,[&](size_t a,size_t b){mt19937_64 r(a*31+bn*1000003ull+NY);vector<u64> my;u64 ww=0,w1=0;for(size_t i=a;i<b;i++){u64 m=MA[i*NY];MA[i*NY]=0;ww+=orb(X[i]);for(int j=0;j<NY;j++)YT[i*NY+j]=255;if(!m){my.push_back(X[i]);w1+=orb(X[i]);continue;}for(int j=0;j<NY&&m;j++){int k=__builtin_ctzll(_pdep_u64(1ull<<r()%__builtin_popcountll(m),m));YT[i*NY+j]=k;m&=~(1ull<<k);}}wt+=ww;n11+=my.size();w11+=w1;lock_guard<mutex> l(mu);L11.insert(L11.end(),my.begin(),my.end());});
  sweep(f8,n,false);double t3=now();
  atomic<u64> safe{0},opn{0},routes{0},noroute{0},exact{0};
  par(n,256,[&](size_t a,size_t b){mt19937_64 r(a*77+bn);struct A{size_t i;vector<pair<u8,u8>> c;size_t p;vector<E> h;};static thread_local vector<A> ac_;size_t na=0;if(ac_.size()<256)ac_.resize(256);u64 sf=0,op=0,ro=0,nr=0;vector<u64> my;
    for(size_t i=a;i<b;i++){if(YT[i*NY]==255)continue;A&z=ac_[na++];z.i=i;z.p=0;z.c.clear();z.h.clear();vector<vector<u8>> l(NY);size_t mxn=0;for(int j=0;j<NY;j++){u64 m=MA[i*NY+j];while(m){l[j].push_back(__builtin_ctzll(m));m&=m-1;}shuffle(l[j].begin(),l[j].end(),r);mxn=max(mxn,l[j].size());if(YT[i*NY+j]!=255)CHECK(l[j].size());}for(size_t k=0;k<mxn;k++)for(int j=0;j<NY;j++)if(k<l[j].size())z.c.push_back({(u8)j,l[j][k]});}
    vector<int> act(na);iota(act.begin(),act.end(),0);struct S3{u64 y,w_;u8 m1,m2;};vector<S3> s3(256);vector<array<u64,48>> hh(256);struct Z{int a;u64 z;u8 m3;};vector<Z> zs;vector<array<u64,48>> kk;vector<char> got(256);
    while(act.size()){for(int q:act){A&z=ac_[q];u64 x=X[z.i];auto [j,m2]=z.c[z.p];S3&s=s3[q];s.m1=YT[z.i*NY+j];s.m2=m2;s.y=ap(F[x>>36][s.m1],x);s.w_=ap(F[s.y>>36][m2],s.y);for(int m=0;m<48;m++){u64 h=mix(cln(ap(F[s.w_>>36][m],s.w_)));hh[q][m]=h;__builtin_prefetch(fblk(h));}}
      zs.clear();for(int q:act){got[q]=0;for(int m=0;m<48;m++)if(ftest(hh[q][m]))zs.push_back({q,ap(F[s3[q].w_>>36][m],s3[q].w_),(u8)m});}{/*first hit of every case first, so later hits can be skipped*/vector<int> o(256,0);vector<pair<int,Z>> t;for(auto&z:zs)t.push_back({o[z.a]++,z});stable_sort(t.begin(),t.end(),[](auto&p,auto&q){return p.first<q.first;});for(size_t e=0;e<t.size();e++)zs[e]=t[e].second;}kk.resize(zs.size());
      for(size_t e=0;e<zs.size();e+=8){size_t e2=min(zs.size(),e+8);for(size_t f=e;f<e2;f++)if(!got[zs[f].a])for(int m=0;m<48;m++){u64 k=cln(ap(F[zs[f].z>>36][m],zs[f].z));kk[f][m]=k;__builtin_prefetch(&HT[mix(k)&HM]);}else kk[f][0]=~0ull;
        for(size_t f=e;f<e2;f++){Z&z=zs[f];if(got[z.a]||kk[f][0]==~0ull)continue;for(int m=0;m<48;m++){long ix=find6(kk[f][m]);if(ix<0)continue;got[z.a]=1;A&q=ac_[z.a];S3&s=s3[z.a];u64 v=ap(F[z.z>>36][m],z.z);E h=elem6(v,ix);h=up(z.z,m,h);h=up(s.w_,z.m3,h);h=up(s.y,s.m2,h);h=up(X[q.i],s.m1,h);CHECK(match(h,phys(X[q.i])));bool sfe=false;for(auto&o:q.h)if(!inQ(o,h)){sfe=true;
              if((mix(X[q.i])&0xfffff)==0){/*direct check from the definition*/exact++;for(auto&b1:B){E b2=mul(inv(h),mul(o,b1));CHECK(!binary_search(B.begin(),B.end(),b2));}}break;}if(sfe)got[z.a]=2;else q.h.push_back(h);break;}}}
      vector<int> nx;for(int q:act){A&z=ac_[q];ro++;if(!got[q])nr++;if(got[q]==2){sf++;continue;}if(++z.p<z.c.size())nx.push_back(q);else{op++;my.push_back(X[z.i]);}}act.swap(nx);}
    safe+=sf;opn+=op;routes+=ro;noroute+=nr;lock_guard<mutex> l(mu);LO.insert(LO.end(),my.begin(),my.end());});
  CHECK(safe+opn+n11==n);auto wr=[&](const string&p,vector<u64>&v){FILE*f=fopen(p.c_str(),"wb");CHECK(f&&fwrite(v.data(),8,v.size(),f)==v.size());CHECK(!fclose(f));};wr(on_,LO);wr(o11,L11);
  Tn+=n;Tw+=wt;Tsafe+=safe;Topen+=opn;T11+=n11;T11w+=w11;Tr+=routes;Tno+=noroute;Tex+=exact;
  char ln[600];snprintf(ln,600,"batch %d classes %zu cosets %lu safe %lu open %lu level11 %lu (cosets %lu) routes %lu noroute %lu direct %lu t9 %.0f t8 %.0f walk %.0f s OK\n",bn,n,wt.load(),safe.load(),opn.load(),n11.load(),w11.load(),routes.load(),noroute.load(),exact.load(),t2-t1,t3-t2,now()-t3);FILE*f=fopen(lg.c_str(),"a");fputs(ln,f);fclose(f);fputs(ln,stdout);}
 printf("%s this run: classes %lu cosets %lu safe %lu open %lu level11 %lu (cosets %lu) routes %lu noroute %lu direct checks %lu t=%.0f\n",end?"END OF INPUT":"stopped",Tn,Tw,Tsafe,Topen,T11,T11w,Tr,Tno,Tex,now()-t0);
}
