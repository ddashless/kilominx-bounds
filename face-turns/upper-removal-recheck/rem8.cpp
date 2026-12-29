// Removal step for 25. Stage 1 cosets gH, H = elements fixing the 8 corners of faces 0,1 (moved by the 4 faces that miss them).
// B = all stage 2 elements of length 16. A coset is safe at level k if it has two words of length k with g1^-1 g2 not in B B^-1,
// or if it is one turn above a safe coset of level k-1. Then every position in it has length <= k+15.
// usage: rem hard65.txt maxlevel threads parts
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
int main(int ac,char**av){setlinebuf(stdout);int EX=atoi(av[2]),TH=atoi(av[3]),PT=atoi(av[4]),p0=atoi(av[5]),p1=atoi(av[6]);/*rem2 hard65 extra(1=level7,2=level8) threads parts first last l6file out*/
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
 // invariant 8 bit hash of a coset: orbits of (piece, place) under the symmetries
 alignas(64) static u8 RT[8][64];{map<pair<int,int>,u8> m;mt19937 r(77);for(int i=0;i<8;i++)for(int l=0;l<60;l++)if(!m.count({i,l})){u8 h=r();for(int z=0;z<4;z++){int y=SY[sg[z]][3*S1[i]],x=SY[sg[z]][l];m[{slot1[y/3],x/3*3+(x%3+3-y%3)%3}]=h;}}for(int i=0;i<8;i++)for(int l=0;l<60;l++)RT[i][l]=m[{i,l}];}
 // level 6 classes; mask of turns that leave levels 0..6
 string lf=av[7];FILE*f=fopen(lf.c_str(),"rb");fseek(f,0,SEEK_END);size_t N=ftell(f)/32;rewind(f);vector<R> L6;vector<u64> old;{vector<R> b(1<<20);size_t n;while((n=fread(b.data(),32,b.size(),f)))for(size_t i=0;i<n;i++){old.push_back(b[i].key);if(!b[i].safe)L6.push_back(b[i]);}fclose(f);f=fopen((lf+".prev").c_str(),"rb");vector<u64> k(1<<20);while((n=fread(k.data(),8,k.size(),f)))old.insert(old.end(),k.begin(),k.begin()+n);fclose(f);}
 // open addressing table of old keys
 size_t HM=(1ull<<28)-1;vector<u64> HT(HM+1,~0ull);auto hh=[&](u64 k){k*=0x9e3779b97f4a7c15ull;return (k^k>>31)&HM;};for(u64 k:old){size_t i=hh(k);while(HT[i]!=~0ull)i=(i+1)&HM;HT[i]=k;}vector<u64>().swap(old);auto isold=[&](u64 k){size_t i=hh(k);while(HT[i]!=~0ull){if(HT[i]==k)return true;i=(i+1)&HM;}return false;};
 size_t M=L6.size();size_t MB=(M+63)/64;vector<array<u8,512>> V(MB);/*images, 64 states at a time*/for(size_t i=0;i<MB*64;i++)for(int j=0;j<8;j++)V[i/64][j*64+i%64]=i<M?L6[i].g[S1[j]]:63;
 vector<E> G(M);for(size_t i=0;i<M;i++)G[i]=L6[i].g;vector<R>().swap(L6);
 vector<array<u64,48>> UP(MB);{vector<thread> th;atomic<size_t> ix{0};atomic<u64> up{0};for(int w=0;w<TH;w++)th.emplace_back([&]{u64 c=0;while(1){size_t a=ix.fetch_add(1024);if(a>=MB)break;for(size_t b=a;b<min(MB,a+1024);b++)for(int t=0;t<48;t++){u64 m=0;for(int x=0;x<64&&b*64+x<M;x++){u8 v[8];for(int j=0;j<8;j++)v[j]=T[t][V[b][j*64+x]];if(!isold(ckey(v)))m|=1ull<<x;}UP[b][t]=m;c+=__builtin_popcountll(m);}}up+=c;});for(auto&t:th)t.join();printf("not safe at 6: %zu classes, turns up %lu\n",M,up.load());}
 vector<u64>().swap(HT);
 alignas(64) static u8 TT[48][64];for(int t=0;t<48;t++)for(int l=0;l<64;l++)TT[t][l]=l<60?T[t][l]:63;
 struct C{u64 k,s;};int opp[12];for(int a=0;a<12;a++)for(int b=0;b<12;b++){bool ok=a!=b&&!adj(a,b);for(int c=0;c<12&&ok;c++)if(adj(a,c)&&adj(b,c))ok=false;if(ok)opp[a]=b;}

 // numbering of the stage 1 table (same as stC): piece order cub, chunk = place of e2, rows of five local numbers
 vector<int> e,a_,b_;for(int c:S1){if(has(c,0)&&has(c,1))e.push_back(c);else if(has(c,0))a_.push_back(c);else b_.push_back(c);}auto nbr=[&](int c,int d){int n=0;for(int x:CF[c])n+=has(d,x);return n==2;};auto mid=[&](vector<int>&v){for(int i=0;i<3;i++)if(!nbr(v[i],e[0])&&!nbr(v[i],e[1])){swap(v[i],v[1]);return;}abort();};mid(a_);mid(b_);
 int cub[8]={e[0],e[1],a_[0],a_[1],a_[2],b_[0],b_[2],b_[1]};const int H0=3*cub[0];int rotTo[60];for(int x=0;x<60;x++)for(int r=0;r<120;r++)if(!FL[r]&&SY[r][x]==H0)rotTo[x]=r;int chunkOf[60];fill(chunkOf,chunkOf+60,-1);int nch=0;{set<int> dn;int sl[20];fill(sl,sl+20,-1);for(int i=0;i<8;i++)sl[cub[i]]=i;auto bk_=[](int l,int k){return l/3*3+(l%3+3-k)%3;};for(int q=0;q<60;q++){if(q/3==cub[0]||dn.count(q))continue;for(int g:sg){int y0=SY[g][3*cub[0]],y1=SY[g][3*cub[1]];int o[2];o[sl[y0/3]]=bk_(SY[g][H0],y0%3);o[sl[y1/3]]=bk_(SY[g][q],y1%3);dn.insert(SY[rotTo[o[0]]][o[1]]);}chunkOf[q]=nch++;}}assert(nch==22);
 int ks[8];for(int i=0;i<8;i++)ks[i]=find(S1.begin(),S1.end(),cub[i])-S1.begin();static u8 LO[60][60];for(int q=0;q<60;q++){int n=0;for(int x=0;x<60;x++)LO[q][x]=(x/3==cub[0]||x/3==q/3)?63:n++;}
 auto rowidx=[](const int*t){static const int B[5]={54,51,48,45,42};size_t r=0;for(int i=0;i<5;i++){int v=t[i];for(int j=0;j<i;j++)v-=3*(t[j]/3<t[i]/3);r=r*B[i]+v;}return r;};
 auto entries=[&](u64 key,vector<vector<u8>>&o){for(int z=0;z<4;z++){u64 k=0;for(int i=0;i<8;i++)k|=KT[z][i][key>>6*i&63];int l[8];for(int i=0;i<8;i++)l[i]=k>>6*ks[i]&63;const int*R=SY[rotTo[l[0]]];int q=R[l[1]],c=chunkOf[q];if(c<0)continue;int t[6];for(int i=0;i<6;i++)t[i]=LO[q][R[l[i+2]]];u64 v=(u64)rowidx(t)<<6|t[5];for(int b=0;b<5;b++)o[c].push_back(v>>8*b);}};
 vector<int> out;if(ac>8)for(int c=0;c<22;c++)out.push_back(open((string(av[8])+"."+to_string(c)).c_str(),O_WRONLY|O_CREAT|O_APPEND,0644));
 for(int p=p0;p<p1;p++){double t0=time(0);const int SB=256;/*sub-buckets by key*/vector<vector<vector<C>>> bk(TH,vector<vector<C>>(SB));vector<thread> th;atomic<size_t> ix{0};
  for(int w=0;w<TH;w++)th.emplace_back([&,w]{auto&B1=bk[w];__m512i RR[8],TV[48];for(int i=0;i<8;i++)RR[i]=_mm512_load_si512(RT[i]);for(int t=0;t<48;t++)TV[t]=_mm512_load_si512(TT[t]);const __m512i P=_mm512_set1_epi8((char)p),MK=_mm512_set1_epi8((char)(PT-1));
    auto emit=[&](const __m512i*y,u64 m,u64 src){__m512i h=_mm512_permutexvar_epi8(y[0],RR[0]);for(int i=1;i<8;i++)h=_mm512_add_epi8(h,_mm512_permutexvar_epi8(y[i],RR[i]));m&=_mm512_cmpeq_epi8_mask(_mm512_and_si512(h,MK),P);if(!m)return;alignas(64) u8 q[8][64];for(int i=0;i<8;i++)_mm512_store_si512(q[i],y[i]);while(m){int x=__builtin_ctzll(m);m&=m-1;u8 v[8];for(int i=0;i<8;i++)v[i]=q[i][x];u64 k=ckey(v);B1[k*0x9e3779b97f4a7c15ull>>56].push_back({k,src+((u64)x<<12)});}};
    while(1){size_t a=ix.fetch_add(256);if(a>=MB)break;for(size_t b=a;b<min(MB,a+256);b++)for(int t=0;t<48;t++){u64 m=UP[b][t];if(!m)continue;__m512i y[8],z[8];for(int i=0;i<8;i++)y[i]=_mm512_permutexvar_epi8(_mm512_loadu_si512(&V[b][i*64]),TV[t]);u64 src=(u64)b<<18|t;if(EX==1){emit(y,m,src);continue;}
      for(int t2=0;t2<48;t2++){if(TF[t2]==TF[t]||(TF[t2]==opp[TF[t]]&&TF[t2]<TF[t]))continue;for(int i=0;i<8;i++)z[i]=_mm512_permutexvar_epi8(y[i],TV[t2]);emit(z,m,src|(u64)t2<<6);}}}});for(auto&t:th)t.join();th.clear();double t1=time(0);
  // group by key; a class is safe if two of its words differ by something outside Q
  auto elem=[&](const C&c,E*o){E g=mul(tn[c.s&63],G[c.s>>12]);if(EX==2)g=mul(tn[c.s>>6&63],g);u64 k;int n=canon(g,o,k);assert(k==c.k);return n;};
  atomic<int> ib{0};atomic<u64> rec{0},cls{0},multi{0},safe{0};mutex mu;for(int w=0;w<TH;w++)th.emplace_back([&]{vector<C> a;vector<u64> o;u64 r=0,c=0,mm=0;while(1){int b=ib++;if(b>=SB)break;a.clear();for(auto&v:bk){a.insert(a.end(),v[b].begin(),v[b].end());vector<C>().swap(v[b]);}sort(a.begin(),a.end(),[](const C&x,const C&y){return x.k<y.k;});r+=a.size();
     for(size_t i=0;i<a.size();){size_t j=i+1;while(j<a.size()&&a[j].k==a[i].k)j++;c++;if(j-i>1){mm++;E o1[4],o2[4];elem(a[i],o1);bool s=false;for(size_t q=i+1;q<j&&!s;q++){int n=elem(a[q],o2);for(int z=0;z<n&&!s;z++)s=!inQ(o1[0],o2[z]);}if(s)o.push_back(a[i].k);}i=j;}}
    rec+=r;cls+=c;multi+=mm;safe+=o.size();vector<vector<u8>> z(22);if(out.size()){for(u64 k:o)entries(k,z);lock_guard<mutex> l(mu);for(int c=0;c<22;c++)if(write(out[c],z[c].data(),z[c].size())!=(ssize_t)z[c].size())abort();}});for(auto&t:th)t.join();
  printf("part %d: words %lu, classes %lu, with several words %lu, safe %lu (%.2f%%) gen %.0f total %.0f s\n",p,rec.load(),cls.load(),multi.load(),safe.load(),100.*safe/max<u64>(1,cls),t1-t0,time(0)-t0);}
}
