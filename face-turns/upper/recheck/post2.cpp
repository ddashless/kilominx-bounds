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
int main(int ac,char**av){string out=av[1];int TH=atoi(av[2]);long b0=0,b1=1e9;setlinebuf(stdout);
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

 // ---- follow-up on the list left over 15 ----
 typedef array<u8,36> M36;auto g0of=[&](u32 x){M36 q;for(int s=0;s<36;s++)q[s]=s;while(ds[x]){bool ok=false;for(int m=0;m<16;m++)if((nb[x][m]>>24)==ds[x]-1u){M36 r;for(int s=0;s<36;s++)r[s]=q[G[m].a[s]];q=r;x=nb[x][m]&0xffffff;ok=true;break;}assert(ok);}return q;};
 auto inv=[](const M36&a){M36 r;for(int s=0;s<36;s++)r[a[s]]=s;return r;};auto mul=[](const M36&a,const M36&b){M36 r;for(int s=0;s<36;s++)r[s]=a[b[s]];return r;};
 auto cos=[&](const M36&g){return (u32)CI(g[24],g[27],g[30],g[33]);};
 auto hidx=[&](const M36&h){int z=LA[h[0]/3|h[3]/3<<3|h[6]/3<<6|h[9]/3<<9]+LB[h[12]/3|h[15]/3<<3|h[18]/3<<6|h[21]/3<<9],o=0,w=1;for(int c=0;c<7;c++)o+=w*(h[3*c]%3),w*=3;return (u32)z*NO+o;};
 auto hmap=[&](u32 z){M36 h;for(int s=0;s<36;s++)h[s]=s;int o=z%NO,t=0;for(int c=0;c<8;c++){int k=c<7?o%3:(21-t)%3;o/=3;t+=k;for(int j=0;j<3;j++)h[3*c+j]=3*perm[z/NO][c]+(k+j)%3;}return h;};
 vector<int> rk(NC,-1);for(size_t i=0;i<cl.size();i++)rk[cl[i]]=i;vector<M36> g0(cl.size()),gi(cl.size());for(size_t i=0;i<cl.size();i++){g0[i]=g0of(cl[i]);assert(cos(g0[i])==cl[i]);gi[i]=inv(g0[i]);}
 // log: which batches are complete, and their counts over 15
 vector<char> have(cl.size(),0);u64 want=0,wdone=0;long nb2=0,keep=0;map<long,u64> per;{ifstream f(out+".log");string ln;while(getline(f,ln)){long b,z;if(sscanf(ln.c_str(),"batch %ld end %ld",&b,&z)!=2||ln.find("sec")==string::npos)continue;size_t q=ln.find(" 15:");assert(q!=string::npos);u64 c=stoull(ln.substr(q+4));assert(!per.count(b));per[b]=c;want+=c;keep=max(keep,z);nb2++;for(size_t i=b*64;i<min(cl.size(),(size_t)b*64+64);i++)have[i]=1,wdone+=wgt[cl[i]];}}
 u64 N=keep/8;printf("batches %ld of %ld, cosets covered with symmetry %lu of %u, list %lu, log says %lu\n",nb2,NB,wdone,NC,N,want);if(N!=want){puts("LIST DOES NOT MATCH LOG");return 1;}
 vector<u64> of(cl.size()+1,0);vector<u32> H(N);{FILE*f=fopen((out+".left").c_str(),"rb");vector<array<u32,2>> b(1<<20);auto pass=[&](auto fn){rewind(f);u64 r=N;while(r){size_t g=fread(b.data(),8,min<u64>(r,b.size()),f);assert(g);for(size_t i=0;i<g;i++)fn(rk[b[i][0]],b[i][1]);r-=g;}};pass([&](int k,u32){assert(k>=0&&have[k]);of[k+1]++;});for(size_t i=0;i<cl.size();i++)of[i+1]+=of[i];auto at=of;pass([&](int k,u32 z){H[at[k]++]=z;});fclose(f);}
 for(size_t k=0;k<cl.size();k++)for(u64 i=of[k]+1;i<of[k+1];i++)assert(H[i-1]<H[i]);
 auto in=[&](int k,u32 z){return binary_search(H.begin()+of[k],H.begin()+of[k+1],z);};
 // all (canonical coset, h) forms of g under the symmetries
 auto listed=[&](const M36&g,bool&known){known=false;u32 best=~0u;for(auto&s:sg)best=min(best,conjC(cos(g),s));int k=rk[best];assert(k>=0);if(!have[k])return true;known=true;for(auto&s:sg)if(conjC(cos(g),s)==best){M36 t;for(int q=0;q<36;q++)t[s[q]]=s[g[q]];assert(cos(t)==best);M36 h=mul(gi[k],t);for(int c=24;c<36;c++)assert(h[c]==c);if(!in(k,hidx(h)))return false;}return true;};
 {// stBr adds only hub turns after its 13-turn words, so the list may hold some positions of length 14 or 15. What must never be listed is a word of 13 turns followed by 2 hub turns.
  // free 15-turn words that are listed go to .odd, to be checked separately. Uniform random positions should be listed at the rate N/total.
  mt19937_64 r(5);u64 bad=0,tst=0,odd=0,fr=0,hit=0,tr=0;ofstream fo(out+".odd");auto rnd=[&](int L,int tail){M36 g;for(int s=0;s<36;s++)g[s]=s;for(int k=0;k<L;k++){auto&m=G[k<L-tail?r()%16:r()%8];M36 q;for(int s=0;s<36;s++)q[s]=g[m.a[s]];g=q;}return g;};
  for(int i=0;i<20000000;i++){bool kn;if(i<1000){u32 z=r()%((u64)NP*NO);assert(hidx(hmap(z))==z);}
   if(i%4<2){M36 g=rnd(15,2);tst++;bad+=listed(g,kn);}else if(i%4==2){M36 g=rnd(15,0);fr++;if(listed(g,kn)){odd++;for(int q=0;q<36;q++)fo<<(int)g[q]<<" \n"[q==35];}}
   else{u32 x=r()%NC;M36 g=mul(g0of(x),hmap(r()%((u64)NP*NO)));tr++;hit+=listed(g,kn);}}
  double tot=(double)NC*NP*NO,ex=0;for(size_t k=0;k<cl.size();k++)ex+=(double)(of[k+1]-of[k])*wgt[cl[k]];
  printf("self test: %lu words of 13 turns + 2 hub turns, %lu listed (must be 0); %lu free words of 15 turns, %lu listed (allowed, written to .odd); %lu uniform positions, %lu listed, %.1f expected\n",tst,bad,fr,odd,tr,hit,ex/tot*tr);if(bad)return 1;}
 atomic<size_t> ix{0};atomic<u64> o16{0},inv_ok{0},unk{0};mutex mu;vector<array<u32,2>> rem,r16;vector<thread> th;for(int w=0;w<TH;w++)th.emplace_back([&]{while(1){size_t k=ix++;if(k>=cl.size())break;vector<array<u32,2>> a,b;for(u64 i=of[k];i<of[k+1];i++){u32 z=H[i];bool all=true;for(int m=0;m<8&&all;m++)all=in(k,(u32)PM[m][z/NO]*NO+OM[m][z%NO]);if(all)b.push_back({cl[k],z});
     bool kn;bool l=listed(inv(mul(g0[k],hmap(z))),kn);if(!kn)unk++;else if(!l)inv_ok++;else a.push_back({cl[k],z});}lock_guard<mutex> l(mu);rem.insert(rem.end(),a.begin(),a.end());r16.insert(r16.end(),b.begin(),b.end());}});for(auto&t:th)t.join();
 u64 both=0;{set<array<u32,2>> R(rem.begin(),rem.end());for(auto&q:r16)both+=R.count(q);}
 printf("over 16 after one more turn: %zu (of those, inverse also listed: %lu)\nover 15: settled by inverse %lu, inverse not computed yet %lu, still open %zu\n",r16.size(),both,inv_ok.load(),unk.load(),rem.size());
 ofstream f(out+".open");for(auto&q:rem)f<<q[0]<<' '<<q[1]<<'\n';ofstream f2(out+".over16");for(auto&q:r16)f2<<q[0]<<' '<<q[1]<<'\n';puts(nb2==NB&&wdone==NC?"COMPLETE":"PARTIAL");}
