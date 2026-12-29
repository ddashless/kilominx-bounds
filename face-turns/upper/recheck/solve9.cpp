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


 // exact follow-up: which positions of a list need more than 15 turns? All positions within 9 turns are held as a filter (three bits per
 // position in one 64-bit word) backed by an exact sorted list of all positions within 8; walk back up to 6 turns from the position.
 // usage: solve9 list threads count known65 oddfile
 size_t cnt=atol(av[3]);alignas(64) u8 rs[64];for(int i=0;i<64;i++)rs[i]=i<12?3*i:63;const __m512i RS=_mm512_load_si512(rs);__m512i LM[16];for(int m=0;m<16;m++){alignas(64) u8 t[64];for(int x=0;x<64;x++)t[x]=x<36?G[m].a[x]:63;LM[m]=_mm512_load_si512(t);}
 auto key=[](__m512i v){alignas(16) u64 q[2];_mm_store_si128((__m128i*)q,_mm512_castsi512_si128(v));u64 a=_pext_u64(q[0],0x3f3f3f3f3f3f3f3full);u32 z=q[1];return a|(u64)_pext_u32(z,0x3f3f)<<48|(u64)((z>>16&63)%3)<<60;};
 auto h1=[](u64 k){k*=0x9e3779b97f4a7c15ull;k=(k^k>>29)*0xbf58476d1ce4e5b9ull;return k^k>>32;};
 const u64 BW=1ull<<30;u64*bl=(u64*)mmap(0,BW*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(bl,BW*8,MADV_HUGEPAGE);auto bits=[](u64 h){return 1ull<<(h&63)|1ull<<(h>>6&63)|1ull<<(h>>12&63);};auto wd=[&](u64 h){return h>>34;};
 vector<u64> S;double T0=time(0);{vector<pair<__m512i,int>> roots;auto rec=[&](auto&&self,__m512i v,int k,int last)->void{if(k==3){roots.push_back({v,last});return;}for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;self(self,_mm512_permutexvar_epi8(v,LM[m]),k+1,f);}};
  // depth 0..2 first, then every subtree from depth 3
  vector<vector<u64>> pt(TH+1);auto ins=[&](u64 q){u64 h=h1(q);__atomic_fetch_or(&bl[wd(h)],bits(h),__ATOMIC_RELAXED);};
  auto top=[&](auto&&self,__m512i v,int k,int last)->void{u64 q=key(v);pt[TH].push_back(q);ins(q);if(k==2)return;for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;self(self,_mm512_permutexvar_epi8(v,LM[m]),k+1,f);}};top(top,RS,0,9);rec(rec,RS,0,9);
  atomic<size_t> ix{0};atomic<u64> n9{0};vector<thread> t;for(int w=0;w<TH;w++)t.emplace_back([&,w]{u64 rb[256];int n=0;u64 c=0;auto add=[&](u64 q){u64 h=h1(q);_mm_prefetch((const char*)&bl[wd(h)],_MM_HINT_T0);u64 o=rb[n&255];if(n>=256)__atomic_fetch_or(&bl[wd(o)],bits(o),__ATOMIC_RELAXED);rb[n&255]=h;n=n>=511?256+((n+1)&255):n+1;c++;};
    auto go=[&](auto&&self,__m512i v,int k,int last)->void{u64 q=key(v);add(q);if(k<=8)pt[w].push_back(q);if(k==9)return;for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;self(self,_mm512_permutexvar_epi8(v,LM[m]),k+1,f);}};
    while(1){size_t i=ix++;if(i>=roots.size())break;go(go,roots[i].first,3,roots[i].second);}for(int i=0;i<min(n,256);i++)__atomic_fetch_or(&bl[wd(rb[i])],bits(rb[i]),__ATOMIC_RELAXED);n9+=c;sort(pt[w].begin(),pt[w].end());pt[w].erase(unique(pt[w].begin(),pt[w].end()),pt[w].end());});for(auto&x:t)x.join();
  sort(pt[TH].begin(),pt[TH].end());S=move(pt[TH]);for(int w=0;w<TH;w++){vector<u64> z;z.reserve(S.size()+pt[w].size());set_union(S.begin(),S.end(),pt[w].begin(),pt[w].end(),back_inserter(z));S.swap(z);vector<u64>().swap(pt[w]);}printf("words within 9 turns: %lu; positions within 8: %zu; %.0f s\n",n9.load(),S.size(),time(0)-T0);}
 vector<u64> ixs((1<<24)+1);{size_t i=0;for(u64 p=0;p<=1<<24;p++){while(i<S.size()&&(S[i]>>38)<p)i++;ixs[p]=i;}}
 // one-bit prefilter for the exact list, so most false alarms never reach the binary search
 const u64 PW=1ull<<27;u64*pf=(u64*)mmap(0,PW*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(pf,PW*8,MADV_HUGEPAGE);for(u64 k:S){u64 h=h1(k)>>31;pf[h>>6]|=1ull<<(h&63);}
 auto in8=[&](u64 q){u64 p=q>>38;return binary_search(S.begin()+ixs[p],S.begin()+ixs[p+1],q);};
 auto in9=[&](__m512i v){u64 k[17],h[17];for(int m=0;m<17;m++){k[m]=key(m<16?_mm512_permutexvar_epi8(v,LM[m]):v);h[m]=h1(k[m])>>31;_mm_prefetch((const char*)&pf[h[m]>>6],_MM_HINT_T0);}for(int m=0;m<17;m++)if(pf[h[m]>>6]>>(h[m]&63)&1&&in8(k[m]))return true;return false;};
 struct Ring{__m512i v[64];u64 h[64];int n;};atomic<u64> fp{0};
 auto drain=[&](Ring&R){int k=R.n;R.n=0;for(int i=0;i<k;i++){u64 b=bits(R.h[i]);if((bl[wd(R.h[i])]&b)==b){if(in9(R.v[i]))return true;fp++;}}return false;};
 auto deep=[&](auto&&self,__m512i v,int k,int last,Ring&R)->bool{for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;__m512i w=_mm512_permutexvar_epi8(v,LM[m]);if(k==1){u64 h=h1(key(w));R.v[R.n]=w;R.h[R.n]=h;_mm_prefetch((const char*)&bl[wd(h)],_MM_HINT_T0);if(++R.n==64&&drain(R))return true;}else if(self(self,w,k-1,f,R))return true;}return false;};
 // smallest number found at most lim, or 99
 auto solve=[&](const M36&g,int lim){alignas(64) u8 v[64];for(int i=0;i<64;i++)v[i]=i<12?g[3*i]:63;__m512i V=_mm512_load_si512(v);if(in9(V))return 9;Ring R;R.n=0;for(int d=1;d+9<=lim;d++)if(deep(deep,V,d,9,R)||drain(R))return d+9;return 99;};
 auto canon=[&](const M36&g){M36 b;b.fill(99);for(const M36&x:{g,inv(g)})for(auto&s:sg){M36 t;for(int q=0;q<36;q++)t[s[q]]=s[x[q]];b=min(b,t);}return b;};
 M36 id;for(int s=0;s<36;s++)id[s]=s;auto rmul=[&](const M36&g,int m){M36 q;for(int s=0;s<36;s++)q[s]=g[G[m].a[s]];return q;};
 {mt19937 r(3);map<int,int> t;for(int i=0;i<400;i++){M36 g=id;int L=9+i%7;for(int k=0;k<L;k++)g=rmul(g,r()%16);int d=solve(g,15);t[d]++;if(d>L){puts("SELF TEST FAILED");return 1;}}printf("self test ok, random words of 9 to 15 turns:");for(auto&q:t)printf(" %d:%d",q.first,q.second);puts("");}
 set<M36> known;{ifstream f(av[4]);while(1){M36 g;bool ok=true;for(int s=0;s<36;s++){int x;if(!(f>>x)){ok=false;break;}g[s]=x;}if(!ok)break;known.insert(canon(g));if(solve(g,15)!=99)puts("KNOWN HARD POSITION SOLVED IN 15");}printf("known positions needing 16: %zu classes, none solved within 15 unless said above\n",known.size());}
 if(ac>5){ifstream f(av[5]);M36 g;int x,s=0;while(f>>x){g[s++]=x;if(s==36){s=0;int b=99;b=solve(g,13);for(int m=0;m<8;m++){M36 a=rmul(g,m);b=min(b,solve(a,13));for(int k=0;k<8;k++)b=min(b,solve(rmul(a,k),13));}printf("listed 15-turn word: length %d, best after up to 2 hub turns %d (99 = over 13, so the pass could not reach it)\n",solve(g,15),b);}}}
 vector<M36> L;{ifstream f(av[1]);u32 a,b;while(f>>a>>b)L.push_back({}),L.back()[0]=0,memcpy(&L.back()[0],&a,4),memcpy(&L.back()[4],&b,4);}size_t raw=L.size();
 {atomic<size_t> ix{0};vector<thread> t;for(int w=0;w<TH;w++)t.emplace_back([&]{while(1){size_t i=ix.fetch_add(1000);if(i>=L.size())break;for(size_t j=i;j<min(L.size(),i+1000);j++){u32 a,b;memcpy(&a,&L[j][0],4);memcpy(&b,&L[j][4],4);L[j]=canon(mul(g0of(a),hmap(b)));}}});for(auto&x:t)x.join();}
 sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());printf("list %zu, classes under symmetry and inverse %zu\n",raw,L.size());for(auto&k:known)if(!binary_search(L.begin(),L.end(),k))puts("KNOWN HARD CLASS IS NOT IN THE LIST");
 mt19937 r(9);shuffle(L.begin(),L.end(),r);if(L.size()>cnt)L.resize(cnt);
 // resumable: blocks of 2000 classes in a fixed order
 string so=string(av[1])+".done"+(cnt<100000000?"_test":"");set<size_t> dn;{ifstream f(so);string w;size_t b;while(f>>w>>b){dn.insert(b);getline(f,w);}}printf("blocks already done %zu\n",dn.size());FILE*fo=fopen(so.c_str(),"a");
 const size_t BS=2000;atomic<size_t> ix{0};mutex mu;vector<thread> th;T0=time(0);for(int w=0;w<TH;w++)th.emplace_back([&]{while(1){size_t b=ix++;if(b*BS>=L.size())break;if(dn.count(b))continue;map<int,u64> h;vector<M36> hd;for(size_t i=b*BS;i<min(L.size(),(b+1)*BS);i++){int d=solve(L[i],15);h[d]++;if(d==99)hd.push_back(L[i]);}
   lock_guard<mutex> l(mu);fprintf(fo,"block %zu",b);for(auto&q:h)fprintf(fo," %d:%lu",q.first,q.second);for(auto&g:hd){fprintf(fo," HARD%s",known.count(g)?"_KNOWN":"_NEW");for(int x:g)fprintf(fo,",%d",x);}fputc('\n',fo);fflush(fo);fsync(fileno(fo));}});for(auto&t:th)t.join();
 printf("ALL BLOCKS DONE, %zu classes, %.0f s, false alarms %lu\n",L.size(),time(0)-T0,fp.load());}
