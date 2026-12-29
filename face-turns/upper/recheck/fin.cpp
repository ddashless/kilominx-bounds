// Independent check of stage 2: every position of the 12 corners not on faces 0,1, moved only by the 4 faces that miss those 8 corners.
// Elements are maps of 36 stickers. H=<u,l> (the two faces adjacent to all the others) acts on 8 corners. Left cosets gH <-> images of the
// other 4 corners. 64 cosets at once, one bit each. S_d(gH) = S_{d-1} closed under one H turn, plus words of length d ending in a non-H turn.
// (setup shared with stBr) stB n p threads firstBatch lastBatch outprefix [cosetlist]
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <mutex>
#include <sys/mman.h>
#include <unistd.h>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;typedef uint16_t u16;
static int CF[20][3],TF[48];static int T[48][60],SY[120][60],FL[120];
int main(int ac,char**av){string out;int TH=atoi(av[2]);long b0=0,b1=1e9;setlinebuf(stdout);
 {ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(int i=0;i<48;i++){int w;f>>TF[i]>>w;for(int&x:T[i])f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};auto adj=[&](int a,int b){int k=0;for(int c=0;c<20;c++)k+=has(c,a)&&has(c,b);return a!=b&&k==2;};
 vector<int> K;for(int f=0;f<12;f++){bool ok=true;for(int c=0;c<20;c++)if(has(c,f)&&(has(c,0)||has(c,1)))ok=false;if(ok)K.push_back(f);}assert(K.size()==4);
 vector<int> hub,rim;for(int f:K){int k=0;for(int g:K)k+=adj(f,g);(k==3?hub:rim).push_back(f);}assert(hub.size()==2&&rim.size()==2&&!adj(rim[0],rim[1]));
 int nw[20];fill(nw,nw+20,-1);int k=0;for(int c=0;c<20;c++)if(has(c,hub[0])||has(c,hub[1]))nw[c]=k++;assert(k==8);for(int c=0;c<20;c++)if(nw[c]<0&&!has(c,0)&&!has(c,1))nw[c]=k++;assert(k==12);
 // generators on 36 stickers. type: 0/1 hub faces, 2/3 rim faces
 struct Mv{u8 a[36],inv[36];int f;};vector<Mv> G;for(int i=0;i<48;i++){int f=-1;for(int j=0;j<2;j++){if(TF[i]==hub[j])f=j;if(TF[i]==rim[j])f=2+j;}if(f<0)continue;Mv m;m.f=f;for(int c=0;c<20;c++)for(int q=0;q<3;q++){int y=T[i][3*c+q];if(nw[c]<0){assert(y==3*c+q);continue;}m.a[3*nw[c]+q]=3*nw[y/3]+y%3;}for(int s=0;s<36;s++)m.inv[m.a[s]]=s;G.push_back(m);}
 assert(G.size()==16);sort(G.begin(),G.end(),[](const Mv&a,const Mv&b){return a.f<b.f;}); // 0..7 are H turns
 // coset graph: images of stickers 24,27,30,33 (corners 8..11)
 vector<int> cid(36*36*36*36,-1);vector<array<u8,4>> cs;for(int a=0;a<36;a++)for(int b=0;b<36;b++)for(int c=0;c<36;c++)for(int d=0;d<36;d++){int A=a/3,B=b/3,C=c/3,D=d/3;if(A==B||A==C||A==D||B==C||B==D||C==D)continue;cid[((a*36+b)*36+c)*36+d]=cs.size();cs.push_back({(u8)a,(u8)b,(u8)c,(u8)d});}
 const u32 NC=cs.size();assert(NC==962280);auto CI=[&](int a,int b,int c,int d){return cid[((a*36+b)*36+c)*36+d];};
 // nb[x][m] = coset of m^-1 x, with its distance to H in the top bits
 vector<array<u32,16>> nb(NC);for(u32 x=0;x<NC;x++)for(int m=0;m<16;m++)nb[x][m]=CI(G[m].inv[cs[x][0]],G[m].inv[cs[x][1]],G[m].inv[cs[x][2]],G[m].inv[cs[x][3]]);
 const u32 home=CI(24,27,30,33);vector<u8> ds(NC,99);{vector<u32> q{home};ds[home]=0;for(size_t i=0;i<q.size();i++)for(u32 y:nb[q[i]])if(ds[y]==99)ds[y]=ds[q[i]]+1,q.push_back(y);assert(q.size()==NC);}
 for(auto&r:nb)for(u32&y:r)y|=(u32)ds[y]<<24;
 // symmetries that keep the four faces: conjugation
 vector<array<int,36>> sg;vector<int> sf;for(int s=0;s<120;s++){array<int,36> q;bool ok=true;for(int c=0;c<20&&ok;c++)if(nw[c]>=0)for(int j=0;j<3;j++){int y=SY[s][3*c+j];if(nw[y/3]<0||(nw[c]<8)!=(nw[y/3]<8)){ok=false;break;}q[3*nw[c]+j]=3*nw[y/3]+y%3;}if(ok)sg.push_back(q);}
 assert(sg.size()==4);auto conjC=[&](u32 x,const array<int,36>&s){int im[4];for(int i=0;i<4;i++)for(int j=0;j<3;j++){int y=s[24+3*i+j];if(y%3==0){int l=cs[x][i];im[y/3-8]=s[l/3*3+(l%3+j)%3];}}return (u32)CI(im[0],im[1],im[2],im[3]);};
 vector<u32> cl;u64 wt=0;vector<u8> wgt(NC,0);for(u32 x=0;x<NC;x++){set<u32> o;for(auto&s:sg)o.insert(conjC(x,s));if(*o.begin()==x)cl.push_back(x),wgt[x]=o.size(),wt+=o.size();}assert(wt==NC);
 {mt19937 r(20261226);shuffle(cl.begin(),cl.end(),r);}
 long NB=(cl.size()+63)/64;b1=min(b1,NB);printf("cosets %zu, batches %ld, doing %ld..%ld\n",cl.size(),NB,b0,b1);
 // numbering of H: 8 corners. first four images give 0..1679, order of the other four gives 0..23, parity removes a factor 2
 vector<u16> LA(4096,0),LB(4096,0);{int c=0;for(int v=0;v<4096;v++){int a[4]={v&7,v>>3&7,v>>6&7,v>>9&7};if(a[0]==a[1]||a[0]==a[2]||a[0]==a[3]||a[1]==a[2]||a[1]==a[3]||a[2]==a[3])continue;LA[v]=12*c++;
   int r=6*((a[1]<a[0])+(a[2]<a[0])+(a[3]<a[0]))+2*((a[2]<a[1])+(a[3]<a[1]))+(a[3]<a[2]);LB[v]=r>>1;}assert(c==1680);}
 const int NP=20160,NO=2187;vector<array<u8,8>> perm(NP);{array<u8,8> a;iota(a.begin(),a.end(),0);vector<char> seen(NP,0);int c=0;do{int s=0;for(int i=0;i<8;i++)for(int j=0;j<i;j++)s^=a[j]>a[i];if(s)continue;int z=LA[a[0]|a[1]<<3|a[2]<<6|a[3]<<9]+LB[a[4]|a[5]<<3|a[6]<<6|a[7]<<9];assert(!seen[z]);seen[z]=1;perm[z]=a;c++;}while(next_permutation(a.begin(),a.end()));assert(c==NP);}
 static u16 PM[8][20160];static int32_t OM[8][2192];for(int m=0;m<8;m++){for(int i=0;i<NP;i++){int a[8];for(int c=0;c<8;c++)a[c]=perm[i][G[m].a[3*c]/3];PM[m][i]=LA[a[0]|a[1]<<3|a[2]<<6|a[3]<<9]+LB[a[4]|a[5]<<3|a[6]<<6|a[7]<<9];}
   for(int o=0;o<NO;o++){int t[8],y=o,s=0;for(int i=0;i<7;i++){t[i]=y%3;y/=3;s+=t[i];}t[7]=(21-s)%3;int z=0,w=1;for(int c=0;c<7;c++){int y2=G[m].a[3*c];z+=w*((t[y2/3]+y2%3)%3);w*=3;}OM[m][o]=z;}for(int o=NO;o<2192;o++)OM[m][o]=0;}

 // ---- exact solver ----
 typedef array<u8,36> M36;auto g0of=[&](u32 x){M36 q;for(int s=0;s<36;s++)q[s]=s;while(ds[x]){bool ok=false;for(int m=0;m<16;m++)if((nb[x][m]>>24)==ds[x]-1u){M36 r;for(int s=0;s<36;s++)r[s]=q[G[m].a[s]];q=r;x=nb[x][m]&0xffffff;ok=true;break;}assert(ok);}return q;};
 auto inv=[](const M36&a){M36 r;for(int s=0;s<36;s++)r[a[s]]=s;return r;};auto mul=[](const M36&a,const M36&b){M36 r;for(int s=0;s<36;s++)r[s]=a[b[s]];return r;};
 auto cos=[&](const M36&g){return (u32)CI(g[24],g[27],g[30],g[33]);};
 auto hidx=[&](const M36&h){int z=LA[h[0]/3|h[3]/3<<3|h[6]/3<<6|h[9]/3<<9]+LB[h[12]/3|h[15]/3<<3|h[18]/3<<6|h[21]/3<<9],o=0,w=1;for(int c=0;c<7;c++)o+=w*(h[3*c]%3),w*=3;return (u32)z*NO+o;};
 auto hmap=[&](u32 z){M36 h;for(int s=0;s<36;s++)h[s]=s;int o=z%NO,t=0;for(int c=0;c<8;c++){int k=c<7?o%3:(21-t)%3;o/=3;t+=k;for(int j=0;j<3;j++)h[3*c+j]=3*perm[z/NO][c]+(k+j)%3;}return h;};
 vector<int> rk(NC,-1);for(size_t i=0;i<cl.size();i++)rk[cl[i]]=i;vector<M36> g0(cl.size()),gi(cl.size());for(size_t i=0;i<cl.size();i++){g0[i]=g0of(cl[i]);assert(cos(g0[i])==cl[i]);gi[i]=inv(g0[i]);}


 // ---- leftovers of the three-face run: file from c3's DUMP mode. usage: fin dump threads depthBack count [complete] ----
 vector<array<int,36>> TM;vector<int> TF2,TP;vector<M36> E;{ifstream f(av[1]);string z;while(f>>z){if(z=="M"){int a,b;f>>a>>b;TF2.push_back(a);TP.push_back(b);array<int,36> q;for(int&x:q)f>>x;TM.push_back(q);}else if(z=="E"){M36 q;for(int i=0;i<36;i++){int x;f>>x;q[i]=x;}E.push_back(q);}else{string l;getline(f,l);}}}
 assert(TM.size()==16);
 // relabel their stickers as mine: find a bijection taking their 16 turns to my 16 turns (my own model decides what a legal turn is)
 int rel[36];int found=0;{vector<int> g1;for(int i=0;i<16;i++)if(TP[i]==1)g1.push_back(i);assert(g1.size()==4);set<array<u8,36>> mine;for(auto&m:G){array<u8,36> q;copy(m.a,m.a+36,q.begin());mine.insert(q);}
  for(int c=0;c<65536&&!found;c++){int as[4]={c&15,c>>4&15,c>>8&15,c>>12};set<int> fs;for(int k:as)fs.insert(G[k].f);if(fs.size()<4)continue;for(int im=0;im<36&&!found;im++){int R[36];fill(R,R+36,-1);R[0]=im;vector<int> q{0};bool ok=true;for(size_t i=0;i<q.size()&&ok;i++)for(int k=0;k<4;k++){int y=TM[g1[k]][q[i]],z=G[as[k]].a[R[q[i]]];if(R[y]<0)R[y]=z,q.push_back(y);else if(R[y]!=z){ok=false;break;}}
    if(!ok||q.size()<36)continue;set<array<u8,36>> got;for(auto&t:TM){array<u8,36> u;for(int s=0;s<36;s++)u[R[s]]=R[t[s]];got.insert(u);}if(got!=mine)continue;/*stickers 3c,3c+1,3c+2 must stay one corner in cyclic order for the maps used below*/bool cy=true;for(int s=0;s<36;s++)cy&=R[s/3*3+(s+1)%3]/3==R[s]/3;if(!cy)continue;copy(R,R+36,rel);found=1;}}}
 if(!found){puts("their turns do not match my model");return 1;}
 for(auto&e:E){M36 u;for(int s=0;s<36;s++)u[rel[s]]=rel[e[s]];for(int c=0;c<12;c++)for(int j=0;j<3;j++)assert(u[3*c+j]/3==u[3*c]/3&&u[3*c+j]%3==(u[3*c]+j)%3);e=u;}
 printf("their turns match my model; %zu leftovers read\n",E.size());
 auto k64=[](const M36&g){u64 k=0;for(int i=0;i<10;i++)k|=(u64)g[3*i]<<6*i;return k|(u64)(g[30]%3)<<60;};
 // their three-face group leaves out one outer face; find it from my relabelled turns: E's are listed for one position of the two corners it alone moves
 int R0=-1;{set<int> im;}
 string mode=ac>5?av[5]:"";if(mode=="complete"){
  map<int,int> cnt3;/*theirs: labels 10,11 are the corners outside H*/int o1=rel[30]/3,o2=rel[33]/3;
  vector<array<int,36>> sy;for(auto&s:sg){int a=s[3*o1]/3,b=s[3*o2]/3;if((a==o1&&b==o2)||(a==o2&&b==o1))sy.push_back(s);}assert(sy.size()==2);
  auto cj=[&](const M36&g,const array<int,36>&s){M36 t;for(int q=0;q<36;q++)t[s[q]]=s[g[q]];return t;};
  vector<u64> F;for(auto&e:E)for(auto&s:sy)F.push_back(k64(cj(e,s)));sort(F.begin(),F.end());F.erase(unique(F.begin(),F.end()),F.end());auto in=[&](const M36&g){return binary_search(F.begin(),F.end(),k64(g));};
  auto test=[&](const M36&e){for(auto&s:sg)if(!in(cj(e,s))||!in(cj(inv(e),s)))return false;return true;};
  u64 iv=0;vector<M36> o;set<u64> seen;for(auto&e:E){iv+=in(inv(e));if(!test(e))continue;u64 b=~0ull;for(auto&s:sg)b=min({b,k64(cj(e,s)),k64(cj(inv(e),s))});if(seen.insert(b).second)o.push_back(e);}
  printf("leftover positions with symmetry %zu; inverse also listed %lu; open classes after all 8 forms %zu\n",F.size(),iv,o.size());E=o;}
 // exact: is g reachable in <=15 (or <=16) turns? S8 = all positions within 8 turns; walk back up to 7 (or 8) turns from g
 // usage: solve listfile threads depthBack count
 int back=atoi(av[3]);size_t cnt=atol(av[4]);alignas(64) u8 rs[64];for(int i=0;i<64;i++)rs[i]=i<12?3*i:63;const __m512i RS=_mm512_load_si512(rs);__m512i LM[16];for(int m=0;m<16;m++){alignas(64) u8 t[64];for(int x=0;x<64;x++)t[x]=x<36?G[m].a[x]:63;LM[m]=_mm512_load_si512(t);}
 auto key=[](__m512i v){alignas(16) u64 q[2];_mm_store_si128((__m128i*)q,_mm512_castsi512_si128(v));u64 a=_pext_u64(q[0],0x3f3f3f3f3f3f3f3full);u32 z=q[1];return a|(u64)_pext_u32(z,0x3f3f)<<48|(u64)((z>>16&63)%3)<<60;};
 auto dfs=[&](auto&&self,__m512i v,int k,int last,auto&fn)->bool{if(fn(key(v),k))return true;if(!k)return false;for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;if(self(self,_mm512_permutexvar_epi8(v,LM[m]),k-1,f,fn))return true;}return false;};
 vector<u64> S;S.reserve(330000000);{auto fn=[&](u64 q,int){S.push_back(q);return false;};dfs(dfs,RS,8,9,fn);}size_t raw=S.size();
 {vector<thread> t;size_t q=S.size()/4;for(int i=0;i<4;i++)t.emplace_back([&,i]{sort(S.begin()+i*q,i==3?S.end():S.begin()+(i+1)*q);});for(auto&x:t)x.join();inplace_merge(S.begin(),S.begin()+q,S.begin()+2*q);inplace_merge(S.begin()+2*q,S.begin()+3*q,S.end());inplace_merge(S.begin(),S.begin()+2*q,S.end());}
 S.erase(unique(S.begin(),S.end()),S.end());u64*bl=(u64*)aligned_alloc(1<<21,1ull<<30);madvise(bl,1ull<<30,MADV_HUGEPAGE);memset(bl,0,1ull<<30);auto hs=[](u64 k){k*=0x9e3779b97f4a7c15ull;return (k^k>>29)*0xbf58476d1ce4e5b9ull>>31;};for(u64 k:S){u64 h=hs(k);bl[h>>6]|=1ull<<(h&63);}
 vector<u64> ixs((1<<24)+1);{size_t i=0;for(u64 p=0;p<=1<<24;p++){while(i<S.size()&&(S[i]>>38)<p)i++;ixs[p]=i;}}
 printf("within 8 turns: %zu words, %zu positions\n",raw,S.size());fflush(stdout);
 auto member=[&](u64 q){u64 p=q>>38;return binary_search(S.begin()+ixs[p],S.begin()+ixs[p+1],q);};
 struct Ring{u64 q[64],h[64];int n;};
 auto drain=[&](Ring&R){int k=R.n;R.n=0;for(int i=0;i<k;i++)if(bl[R.h[i]>>6]>>(R.h[i]&63)&1)if(member(R.q[i]))return true;return false;};
 // visits every word of exactly k more turns, testing the ends in batches so memory waits overlap
 auto deep=[&](auto&&self,__m512i v,int k,int last,Ring&R)->bool{for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;__m512i w=_mm512_permutexvar_epi8(v,LM[m]);if(k==1){u64 q=key(w),h=hs(q);R.q[R.n]=q;R.h[R.n]=h;_mm_prefetch((const char*)&bl[h>>6],_MM_HINT_T0);if(++R.n==64&&drain(R))return true;}else if(self(self,w,k-1,f,R))return true;}return false;};
 auto solve=[&](const M36&g){alignas(64) u8 v[64];for(int i=0;i<64;i++)v[i]=i<12?g[3*i]:63;__m512i V=_mm512_load_si512(v);if(member(key(V)))return 8;Ring R;R.n=0;for(int d=1;d<=back;d++)if(deep(deep,V,d,9,R)||drain(R))return d+8;return 99;};
 {mt19937 r(3);map<int,int> t;for(int i=0;i<40;i++){M36 g=g0of(home);int L=back+8;for(int k=0;k<L;k++){auto&m=G[r()%16];M36 q;for(int s=0;s<36;s++)q[s]=g[m.a[s]];g=q;}int d=solve(g);t[d]++;if(d>L){puts("SELF TEST FAILED");return 1;}}printf("self test ok (random %d-turn words)\n",back+8);}

 mt19937 r(9);shuffle(E.begin(),E.end(),r);if(E.size()>cnt)E.resize(cnt);
 atomic<size_t> ix{0};map<int,u64> hist;mutex mu;ofstream fo(string(av[1])+".hard");vector<thread> th;double T0=time(0);for(int w=0;w<TH;w++)th.emplace_back([&]{while(1){size_t i=ix++;if(i>=E.size())break;int d=solve(E[i]);lock_guard<mutex> l(mu);hist[d]++;if(d==99){for(int x:E[i])fo<<x<<' ';fo<<endl;}}});for(auto&t:th)t.join();
 for(auto&q:hist)printf("%s %d: %lu\n",q.first==99?"needs more than":"length at most",q.first==99?back+8:q.first,q.second);printf("%.0f s\n",time(0)-T0);}
