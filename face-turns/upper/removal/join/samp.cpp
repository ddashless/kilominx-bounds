// Sample check of the removal step for 25. Draws random stage 1 cosets outside T10 (table S/L0.bin) and looks for two words of
// length 10 whose quotient is outside Q = B B^-1. Words are 4 turns + one stored representative of a level 6 class.
// "safe" is certain; "open" only means that no such pair was found with one representative per level 6 class.
// usage: samp hard65.txt nsamples threads seed l6file table out
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
#include <immintrin.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;
static int CF[20][3],TF[48];static int T[48][60],SY[120][60],FL[120];
typedef array<u8,20> E;               // image of sticker 3c for each corner c
static inline int im(const E&g,int s){int y=g[s/3];return y/3*3+(y+s%3)%3;} // y%3+s%3 mod 3, corner order kept below
struct R{u64 key;E g;u8 safe,pad[3];};static_assert(sizeof(R)==32);
int main(int ac,char**av){setlinebuf(stdout);size_t NS=atol(av[2]);int TH=atoi(av[3]),SEED=atoi(av[4]);
 {ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(int i=0;i<48;i++){int w;f>>TF[i]>>w;for(int&x:T[i])f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 for(auto&t:T)for(int s=0;s<60;s++)assert(t[s]/3==t[s/3*3]/3&&t[s]%3==(t[s/3*3]+s)%3);
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};auto adj=[&](int a,int b){int k=0;for(int c=0;c<20;c++)k+=has(c,a)&&has(c,b);return a!=b&&k==2;};
 vector<int> S1;for(int c=0;c<20;c++)if(has(c,0)||has(c,1))S1.push_back(c);assert(S1.size()==8);
 vector<int> K;for(int f=0;f<12;f++){bool ok=true;for(int c:S1)if(has(c,f))ok=false;if(ok)K.push_back(f);}assert(K.size()==4);
 vector<int> hub;for(int f:K){int k=0;for(int g:K)k+=adj(f,g);if(k==3)hub.push_back(f);}assert(hub.size()==2);
 int nw[20];fill(nw,nw+20,-1);int k0=0;for(int c=0;c<20;c++)if(has(c,hub[0])||has(c,hub[1]))nw[c]=k0++;for(int c=0;c<20;c++)if(nw[c]<0&&!has(c,0)&&!has(c,1))nw[c]=k0++;assert(k0==12);int on[12];for(int c=0;c<20;c++)if(nw[c]>=0)on[nw[c]]=c;
 E id;for(int c=0;c<20;c++)id[c]=3*c;
 auto mul=[](const E&a,const E&b){E r;for(int c=0;c<20;c++)r[c]=im(a,b[c]);return r;};auto inv=[](const E&a){E r;for(int c=0;c<20;c++)r[a[c]/3]=3*c+(3-a[c]%3)%3;return r;};
 // symmetries that keep the pair of faces
 vector<int> sg;for(int s=0;s<120;s++){bool ok=true;for(int c:S1){int d=SY[s][3*c]/3;ok&=has(d,0)||has(d,1);}if(ok)sg.push_back(s);}assert(sg.size()==4);
 int SI[120][60];for(int s=0;s<120;s++)for(int x=0;x<60;x++)SI[s][SY[s][x]]=x;
 auto cj=[&](const E&g,int s){E r;for(int c=0;c<20;c++)r[c]=SY[s][im(g,SI[s][3*c])];return r;};
 auto key=[&](const E&g){u64 k=0;for(int i=0;i<8;i++)k|=(u64)g[S1[i]]<<6*i;return k;};
 auto full=[&](const E&g){unsigned __int128 k=0;for(int c=0;c<20;c++)k=k*60+g[c];return k;};
 E tn[48];for(int t=0;t<48;t++)for(int c=0;c<20;c++)tn[t][c]=T[t][3*c];
 // B and Q = B B^-1
 vector<E> B;{ifstream f(av[1]);int x;vector<int> v;while(f>>x)v.push_back(x);assert(v.size()%36==0&&v.size());for(size_t i=0;i<v.size();i+=36){E g=id;for(int n=0;n<12;n++){int y=v[i+3*n];g[on[n]]=3*on[y/3]+y%3;}for(int s:sg){B.push_back(cj(g,s));B.push_back(inv(cj(g,s)));}}sort(B.begin(),B.end());B.erase(unique(B.begin(),B.end()),B.end());}
 for(auto&b:B)assert(key(b)==key(id));
 typedef unsigned __int128 u128;vector<u128> Q;for(auto&a:B)for(auto&b:B)Q.push_back(full(mul(a,inv(b))));sort(Q.begin(),Q.end());Q.erase(unique(Q.begin(),Q.end()),Q.end());
 vector<u32> qb(1<<21);for(auto q:Q){u64 h=(u64)(q^(q>>64))*0x9e3779b97f4a7c15ull>>38;qb[h>>5]|=1u<<(h&31);}
 printf("elements of length 16: %zu, quotients %zu\n",B.size(),Q.size());
 auto inQ=[&](const E&a,const E&b){u128 q=full(mul(inv(a),b));u64 h=(u64)(q^(q>>64))*0x9e3779b97f4a7c15ull>>38;return (qb[h>>5]>>(h&31)&1)&&binary_search(Q.begin(),Q.end(),q);};

 auto canon=[&](const E&g,E*o,u64&bk){int n=0;bk=~0ull;for(int s:sg){E c=cj(g,s);u64 k=key(c);if(k<bk)bk=k,n=0;if(k==bk)o[n++]=c;}return n;};
 // key only, by table: conj of image vector
 int slot1[20];fill(slot1,slot1+20,-1);for(int i=0;i<8;i++)slot1[S1[i]]=i;
 static u64 KT[4][8][64];static int KS[4][8];for(int z=0;z<4;z++)for(int i=0;i<8;i++){int y=SY[sg[z]][3*S1[i]];int j=slot1[y/3];assert(j>=0);for(int l=0;l<60;l++){int m=SY[sg[z]][l];/*new image of 3c'+k is m*/KT[z][i][l]=(u64)(m/3*3+(m%3+3-y%3)%3)<<6*j;}}
 auto ckey=[&](const u8*v){u64 b=~0ull;for(int z=0;z<4;z++){u64 k=0;for(int i=0;i<8;i++)k|=KT[z][i][v[i]];b=min(b,k);}return b;};
 {mt19937 r(5);for(int q=0;q<2000;q++){E g=id;for(int i=0;i<12;i++)g=mul(tn[r()%48],g);E o[4];u64 k;canon(g,o,k);u8 v[8];for(int i=0;i<8;i++)v[i]=g[S1[i]];assert(ckey(v)==k);}}
 // numbering of the stage 1 table (same as stC): piece order cub, chunk = place of e2, rows of five local numbers
 vector<int> e,a_,b_;for(int c:S1){if(has(c,0)&&has(c,1))e.push_back(c);else if(has(c,0))a_.push_back(c);else b_.push_back(c);}auto nbr=[&](int c,int d){int n=0;for(int x:CF[c])n+=has(d,x);return n==2;};auto mid=[&](vector<int>&v){for(int i=0;i<3;i++)if(!nbr(v[i],e[0])&&!nbr(v[i],e[1])){swap(v[i],v[1]);return;}abort();};mid(a_);mid(b_);
 int cub[8]={e[0],e[1],a_[0],a_[1],a_[2],b_[0],b_[2],b_[1]};const int H0=3*cub[0];int rotTo[60];for(int x=0;x<60;x++)for(int r=0;r<120;r++)if(!FL[r]&&SY[r][x]==H0)rotTo[x]=r;int chunkOf[60];fill(chunkOf,chunkOf+60,-1);int nch=0;{set<int> dn;int sl[20];fill(sl,sl+20,-1);for(int i=0;i<8;i++)sl[cub[i]]=i;auto bk_=[](int l,int k){return l/3*3+(l%3+3-k)%3;};for(int q=0;q<60;q++){if(q/3==cub[0]||dn.count(q))continue;for(int g:sg){int y0=SY[g][3*cub[0]],y1=SY[g][3*cub[1]];int o[2];o[sl[y0/3]]=bk_(SY[g][H0],y0%3);o[sl[y1/3]]=bk_(SY[g][q],y1%3);dn.insert(SY[rotTo[o[0]]][o[1]]);}chunkOf[q]=nch++;}}assert(nch==22);
 int ks[8];for(int i=0;i<8;i++)ks[i]=find(S1.begin(),S1.end(),cub[i])-S1.begin();static u8 LO[60][60];for(int q=0;q<60;q++){int n=0;for(int x=0;x<60;x++)LO[q][x]=(x/3==cub[0]||x/3==q/3)?63:n++;}
 auto rowidx=[](const int*t){static const int B[5]={54,51,48,45,42};size_t r=0;for(int i=0;i<5;i++){int v=t[i];for(int j=0;j<i;j++)v-=3*(t[j]/3<t[i]/3);r=r*B[i]+v;}return r;};

 vector<E> G;vector<u64> KY;{FILE*f=fopen(av[5],"rb");assert(f);vector<R> b(1<<20);size_t n;while((n=fread(b.data(),32,b.size(),f)))for(size_t i=0;i<n;i++)if(!b[i].safe)G.push_back(b[i].g),KY.push_back(b[i].key);fclose(f);}
 const size_t HM=(1u<<27)-1;assert(KY.size()<HM*3/4);vector<u32> HT(HM+1,~0u);auto hh=[&](u64 k){k*=0x9e3779b97f4a7c15ull;return (k^k>>31)&HM;};
 for(size_t i=0;i<KY.size();i++){size_t h=hh(KY[i]);while(HT[h]!=~0u)h=(h+1)&HM;HT[h]=i;}printf("level 6 unsafe classes %zu\n",KY.size());
 auto find6=[&](u64 k)->long{size_t h=hh(k);while(HT[h]!=~0u){if(KY[HT[h]]==k)return HT[h];h=(h+1)&HM;}return -1;};
 static const size_t ROWS=54ull*51*48*45*42,CB=ROWS*5+64;int fd=open(av[6],O_RDONLY);assert(fd>=0);
 auto inT=[&](u64 key){int seen=0,r=0;for(int z=0;z<4;z++){u64 k=0;for(int i=0;i<8;i++)k|=KT[z][i][key>>6*i&63];int l[8];for(int i=0;i<8;i++)l[i]=k>>6*ks[i]&63;const int*R=SY[rotTo[l[0]]];int q=R[l[1]],c=chunkOf[q];if(c<0)continue;int t[6];for(int i=0;i<6;i++)t[i]=LO[q][R[l[i+2]]];
   u64 V=(1ull<<54)-1;for(int j=0;j<5;j++)V&=~(7ull<<t[j]/3*3);assert(V>>t[5]&1);int b=__builtin_popcountll(V&((1ull<<t[5])-1));u8 x;assert(pread(fd,&x,1,c*CB+5*rowidx(t)+b/8)==1);int v=x>>(b&7)&1;if(seen)assert(v==r);r=v;seen=1;}assert(seen);return r;};
 assert(inT(key(id)));{mt19937 r(9);for(int q=0;q<3000;q++){E g=id;int n=1+r()%8;for(int i=0;i<n;i++)g=mul(tn[r()%48],g);assert(inT(ckey([&]{static thread_local u8 v[8];for(int i=0;i<8;i++)v[i]=g[S1[i]];return v;}())));}}puts("table lookup self test passed");
 int opp[12];for(int a=0;a<12;a++)for(int b=0;b<12;b++){bool ok=a!=b&&!adj(a,b);for(int c=0;c<12&&ok;c++)if(adj(a,c)&&adj(b,c))ok=false;if(ok)opp[a]=b;}
 int ti[48];for(int t=0;t<48;t++){ti[t]=-1;for(int u=0;u<48;u++)if(mul(tn[u],tn[t])==id)ti[t]=u;assert(ti[t]>=0);}
 // the puzzle has no centres, so a coset is taken up to whole-puzzle rotation: a word may solve it in any of the 60 frames
 static E rtI[120];for(int q=0;q<120;q++)if(!FL[q])for(int c=0;c<20;c++)rtI[q][c]=SI[q][3*c];
 for(int q=0;q<120;q++)if(!FL[q])for(int x=0;x<60;x++)assert(im(rtI[q],SY[q][x])==x);
 mutex mu;atomic<u64> drawn{0},left{0},safe{0},open_{0},none{0},words{0};FILE*fo=fopen(av[7],"a");double t0=time(0);vector<thread> th;
 for(int w=0;w<TH;w++)th.emplace_back([&,w]{mt19937_64 r(SEED*1000+w);vector<int> ro;for(int i=0;i<120;i++)if(!FL[i])ro.push_back(i);while(left<NS){u8 v[8];int used=0;for(int i=0;i<8;i++){int c;do c=r()%20;while(used>>c&1);used|=1<<c;v[i]=3*c+r()%3;}drawn++;u64 k0=ckey(v);if(inT(k0))continue;left++;
   for(int i=0;i<8;i++)v[i]=k0>>6*i&63;int od[48];iota(od,od+48,0);shuffle(od,od+48,r);vector<E> ws;bool ok=false;
   auto hit=[&](long ix,const int*t,const u8*y,int rot){u64 ky=0;for(int i=0;i<8;i++)ky|=(u64)y[i]<<6*i;bool any=false;for(int s:sg){E h=cj(G[ix],s);if(key(h)!=ky)continue;any=true;for(int i=3;i>=0;i--)h=mul(tn[ti[t[i]]],h);h=mul(rtI[rot],h);assert(key(h)==k0);for(auto&o:ws)if(!inQ(o,h)){ok=true;return;}ws.push_back(h);if(ws.size()>64)ws.erase(ws.begin()+32);}assert(any);};
   auto good=[&](int a,int b){return TF[a]!=TF[b]&&!(opp[TF[a]]==TF[b]&&TF[b]<TF[a]);};
   auto ap=[&](int t,const u8*x,u8*y){for(int i=0;i<8;i++)y[i]=T[t][x[i]];};
   u8 v0[8];memcpy(v0,v,8);shuffle(ro.begin(),ro.end(),r);for(int rot:ro){if(ok)break;for(int i=0;i<8;i++)v[i]=SY[rot][v0[i]];u8 y1[8],y2[8],y3[8],y4[48][8];int t[4];for(int a:od){if(ok)break;t[0]=a;ap(a,v,y1);for(int b:od){if(ok)break;if(!good(a,b))continue;t[1]=b;ap(b,y1,y2);for(int c:od){if(ok)break;if(!good(b,c))continue;t[2]=c;ap(c,y2,y3);u64 kk[48];for(int d=0;d<48;d++)if(good(c,d)){ap(d,y3,y4[d]);kk[d]=ckey(y4[d]);__builtin_prefetch(&HT[hh(kk[d])]);}
     for(int d=0;d<48&&!ok;d++)if(good(c,d)){long ix=find6(kk[d]);if(ix>=0){t[3]=d;hit(ix,t,y4[d],rot);}}}}}}
   int st=ok?1:ws.empty()?2:0;(st==1?safe:st==2?none:open_)++;words+=ws.size();lock_guard<mutex> l(mu);fprintf(fo,"%lu %d\n",k0,st);u64 n=safe+open_+none;if(n%100==0){fflush(fo);printf("tested %lu of %lu drawn: safe %lu, open %lu, no 10-turn word %lu, %.0f s\n",n,drawn.load(),safe.load(),open_.load(),none.load(),time(0)-t0);}}});
 for(auto&t:th)t.join();fclose(fo);printf("done: drawn %lu, outside T10 %lu, safe %lu, open %lu, no 10-turn word %lu, %.0f s\n",drawn.load(),left.load(),safe.load(),open_.load(),none.load(),time(0)-t0);}
