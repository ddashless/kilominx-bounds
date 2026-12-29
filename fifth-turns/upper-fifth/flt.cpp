// Stage B with a bigger subgroup: K = 4 faces on 12 corners, H = <U,L,F> on 10 corners (35,712,835,200 positions).
// One coset of H at a time, one bit per position. Words are listed to length p; after that the coset is extended by H's own turns.
// Twists are indexed by corner piece, so appending a turn is a translation of the twist vector inside a row.
// (setup copied from c3.cpp) flt level out log in...: keep leftovers of that level all of whose images under the 4 symmetries and inversion are leftovers too
// original usage: [FTM=1] c3 n p first last threads out   (n target, cosets first..last-1, resumes from out.log)
// out: records of 4 u32 {coset key, row, twist index, level} for levels where at most CAP positions are left
#include "../../face-turns/upper/geo.h"
#include <sys/mman.h>
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int ac,char**av){
 bool FTM=getenv("FTM");auto ev=[](const char*s,long d){return getenv(s)?atol(getenv(s)):d;};const int SL=ev("SL",FTM?4:6),NC=ev("NC",FTM?9:13);const u64 CAP=ev("CAP",1000000);
 Geo g;vector<int> fs;for(int f=0;f<12;f++){bool ok=true;for(int c:g.fc[f])ok&=c<12;if(ok)fs.push_back(f);}assert(fs.size()==4);
 int R=-1;for(int f:fs){int k=0;for(int h:fs)k+=g.adj[f][h];if(k==2&&R<0)R=f;}assert(R>=0);
 auto inH=[&](int f){return f!=R;};int lab[20],o=0;for(int c=12;c<20;c++)lab[c]=c;for(int ps=0;ps<2;ps++)for(int c=0;c<12;c++){bool in=false;for(int f:fs)if(inH(f))in|=count(g.fc[f].begin(),g.fc[f].end(),c)>0;if(in==(ps==0))lab[c]=o++;if(ps==0&&c==11)assert(o==10);}
 vector<Move> mv;vector<int> isH,wt,g1;for(auto&m:g.mv)if(count(fs.begin(),fs.end(),m.face)){Move q=m;for(int s=0;s<60;s++)q.p[3*lab[s/3]+s%3]=3*lab[m.p[s]/3]+m.p[s]%3;int w=FTM||m.pw==1||m.pw==4?1:2;if(w==1)g1.push_back(mv.size());mv.push_back(q);isH.push_back(inH(m.face));wt.push_back(w);}
 Geo gg=g;gg.mv=mv;vector<u64> c1;auto d1=bfs(gg,{10,11},g1,c1,36);
 vector<array<int,60>> sy,all4;for(int c=0;c<20;c++){int pr[6][3]={{0,1,2},{1,2,0},{2,0,1},{1,0,2},{0,2,1},{2,1,0}};for(auto&q:pr){
   V3 a=g.F[g.cf[0][0]],b=g.F[g.cf[0][1]],d=g.F[g.cf[0][2]];V3 A=g.F[g.cf[c][q[0]]],B=g.F[g.cf[c][q[1]]],D=g.F[g.cf[c][q[2]]];double det=dot(a,cross(b,d));V3 bd=cross(b,d),da=cross(d,a),ab=cross(a,b);
   auto M=[&](V3 v){double x=dot(v,bd)/det,y=dot(v,da)/det,z=dot(v,ab)/det;V3 r;for(int i=0;i<3;i++)r[i]=x*A[i]+y*B[i]+z*D[i];return r;};
   bool ok=true;for(int f:fs)ok&=(bool)count(fs.begin(),fs.end(),g.findF(M(g.F[f])));if(!ok)continue;bool keep=g.findF(M(g.F[R]))==R;
   array<int,60> s;for(int e=0;e<60;e++){int k=g.sid(g.findC(M(g.C[e/3])),g.findF(M(g.F[g.cf[e/3][e%3]])));s[3*lab[e/3]+e%3]=3*lab[k/3]+k%3;}all4.push_back(s);if(keep)sy.push_back(s);}}
 assert(sy.size()==2);
 auto conj=[&](u32 x,const array<int,60>&s){int t[2]={(int)x/36,(int)x%36},q[2]={0,0};for(int k=0;k<2;k++)for(int j=0;j<3;j++){int img=s[3*(10+k)+j];if(img%3==0)q[img/3-10]=s[t[k]/3*3+(t[k]%3+j)%3];}return (u32)(q[0]*36+q[1]);};
 vector<u32> cs;size_t tot=0,w2=0;for(u32 i=0;i<d1.size();i++)if(d1[i]!=255){tot++;set<u32> ob;for(auto&s:sy)ob.insert(conj(i,s));if(*ob.begin()==i)cs.push_back(i),w2+=ob.size();}assert(tot==1188&&w2==1188);
 stable_sort(cs.begin(),cs.end(),[&](u32 a,u32 b){return d1[a]<d1[b];});
 // rows: even permutations of 10 corners as first five places, then the order of the last five up to parity
 const u32 NR=1814400;const int RW=729;const u64 M20=0x0f0f0f0f0full;
 static uint16_t T1[1<<20];static u8 T2[1<<20];vector<array<u8,16>> pm(NR);
 {int k=0;auto key=[](const u8*a){u32 r=0;for(int i=0;i<5;i++)r|=a[i]<<4*i;return r;};auto five=[&](auto fn){for(int a=0;a<100000;a++){u8 d[5];int x=a;for(int i=0;i<5;i++)d[i]=x%10,x/=10;bool ok=true;for(int i=0;i<5;i++)for(int j=0;j<i;j++)ok&=d[i]!=d[j];if(ok)fn(d);}};
  five([&](u8*d){T1[key(d)]=k++;int r=0;for(int i=0;i<4;i++){int c=0;for(int j=i+1;j<5;j++)c+=d[j]<d[i];r=r*(5-i)+c;}T2[key(d)]=r>>1;});assert(k==30240);
  vector<char> got(NR);five([&](u8*d){u8 rest[5];int z=0;for(int v=0;v<10;v++)if(!count(d,d+5,v))rest[z++]=v;do{array<u8,16> a{};copy(d,d+5,a.begin());copy(rest,rest+5,a.begin()+5);int s=0;for(int i=0;i<10;i++)for(int j=0;j<i;j++)s^=a[j]>a[i];if(s)continue;u32 r=T1[key(d)]*60u+T2[key(rest)];assert(!got[r]);got[r]=1;pm[r]=a;}while(next_permutation(rest,rest+5));});assert(count(got.begin(),got.end(),1)==(long)NR);}
 auto rank=[&](__m128i pos){return T1[_pext_u64(_mm_cvtsi128_si64(pos),M20)]*60u+T2[_pext_u64(_mm_cvtsi128_si64(_mm_srli_si128(pos,5)),M20)];};
 // H's single turns: for a destination row, the source row and the twist added on the way
 struct G{alignas(16) u8 ip[16],tw[16];};vector<G> gen;for(int m:g1)if(isH[m]){G q{};for(int x=0;x<10;x++){int l=mv[m].p[3*x];q.ip[l/3]=x;q.tw[x]=l%3;}gen.push_back(q);}
 static int ix27[27][32];for(int d=0;d<27;d++)for(int w=0;w<32;w++){int r=0,q=1,a=w,b=d;for(int i=0;i<3;i++){r+=((a%3-b%3+3)%3)*q;q*=3;a/=3;b/=3;}ix27[d][w]=w<27?r:31;}
 struct Tr{u32 mA,mB;int sA,sB;};static Tr tr[3][3];{int st[3]={1,3,9};for(int d=0;d<3;d++)for(int a=0;a<3;a++){Tr t{0,0,a*st[d],(3-a)%3*st[d]};for(int b=0;b<27;b++){if(b/st[d]%3+a<3)t.mA|=1u<<b;else t.mB|=1u<<b;}tr[d][a]=t;}}
 const u32 M27=(1u<<27)-1;
 alignas(64) u8 tp[64]={},tt[64]={};for(int s=0;s<36;s++)tp[s]=s/3,tt[s]=s%3;__m512i Tp=_mm512_load_si512(tp),Tt=_mm512_load_si512(tt);
 const __m128i Ord=_mm_setr_epi8(0,1,2,-1,3,4,5,-1,6,7,8,-1,-1,-1,-1,-1),W139=_mm_setr_epi8(1,3,9,0,1,3,9,0,1,3,9,0,0,0,0,0),One=_mm_set1_epi16(1);
 auto dig=[&](__m128i t){return _mm_madd_epi16(_mm_maddubs_epi16(_mm_shuffle_epi8(t,Ord),W139),One);}; // three base-27 digits
 vector<__m512i> MV;for(auto&m:mv)MV.push_back(_mm512_load_si512(m.p));const int NM=mv.size();
 vector<vector<int>> nxt(17);u32 okm[17]={};for(int a=0;a<17;a++)for(int b=0;b<NM;b++){if(a<16){if(mv[a].face==mv[b].face)continue;if(gg.commute(a,b)&&mv[b].face<mv[a].face)continue;}nxt[a].push_back(b);okm[a]|=1u<<b;}
 struct Suf{alignas(64) u8 p[64];};vector<Suf> sl[4];vector<u32> so[4];vector<u8> sf[4];
 for(int z=0;z<4;z++){vector<tuple<u32,u8,Suf>> tmp;const int WL=SL-(z>>1);int cw=0;vector<int> w;auto rec=[&](auto&&self,int last)->void{if(cw==WL){if(!(z&1)&&isH[w.back()])return;Suf q;for(int i=0;i<64;i++){u8 v=i;if(i<60)for(int m:w)v=mv[m].p[v];q.p[i]=v;}int iv[60];for(int i=0;i<60;i++)iv[q.p[i]]=i;tmp.push_back({iv[30]*36+iv[33],(u8)w[0],q});return;}
    for(int m:nxt[last]){if(cw+wt[m]>WL)continue;w.push_back(m);cw+=wt[m];self(self,m);cw-=wt[m];w.pop_back();}};rec(rec,16);
  sort(tmp.begin(),tmp.end(),[](auto&a,auto&b){return get<0>(a)<get<0>(b);});so[z].assign(36*36+1,0);for(auto&t:tmp){so[z][get<0>(t)+1]++;sf[z].push_back(get<1>(t));sl[z].push_back(get<2>(t));}for(size_t i=1;i<so[z].size();i++)so[z][i]+=so[z][i-1];}

 assert(all4.size()==4);const u32 lv=atoi(av[1]);typedef array<u8,36> E;map<u32,E> St;for(u32 X:cs){int t[2]={(int)X/36,(int)X%36},d=d1[X];vector<int> w;while(d)for(int m:g1){int a=mv[m].p[t[0]],b=mv[m].p[t[1]];if(d1[a*36+b]==d-1){t[0]=a;t[1]=b;w.push_back(m);d--;break;}}E st;for(int s=0;s<36;s++){u8 z=s;for(int m:w)z=mv[m].p[z];st[z]=s;}St[X]=st;}
 auto elem=[&](const array<u32,3>&x){const E&st=St.at(x[0]);E W;int e=x[2],sm=0;for(int c=0;c<12;c++){int pos=c<10?pm[x[1]][c]:c,tw=0;if(c<9){tw=e%3;e/=3;sm+=tw;}else if(c==9)tw=(30-sm)%3;for(int j=0;j<3;j++)W[st[3*c+j]]=3*pos+(j+tw)%3;}return W;};
 auto images=[&](const E&W){vector<array<u32,3>> o;for(int inv=0;inv<2;inv++)for(auto&s:all4){E V,I;for(int i=0;i<36;i++)V[s[i]]=s[W[i]];for(int i=0;i<36;i++)I[V[i]]=i;if(inv)swap(V,I);u32 X=I[30]*36+I[33];auto it=St.find(X);if(it==St.end())continue;const E&st=it->second;alignas(16) u8 pos[16]={};int e=0,q=1,sm=0;
    for(int c=0;c<12;c++){int l=V[st[3*c]];if(c>=10){assert(l==3*c);continue;}pos[c]=l/3;sm+=l%3;if(c<9)e+=l%3*q,q*=3;}assert(sm%3==0);o.push_back({X,rank(_mm_load_si128((__m128i*)pos)),(u32)e});}return o;};

 auto pack=[](const array<u32,3>&x){return (u64)x[0]<<36|(u64)x[1]<<15|x[2];};auto unpack=[](u64 k){return array<u32,3>{(u32)(k>>36),(u32)(k>>15&0x1fffff),(u32)(k&0x7fff)};};
 // usage: flt level out log in... ; the log must list every coset, otherwise a missing image would pass for a settled one
 {set<u32> h;ifstream f(av[3]);string l,a;u32 c;while(getline(f,l)){istringstream q(l);q>>a>>c;if(a=="coset")h.insert(c);}size_t miss=0;for(u32 X:cs)miss+=!h.count(X);printf("cosets missing from the log: %zu\n",miss);if(miss&&!getenv("TEST"))return 1;}
 vector<u64> v;for(int i=4;i<ac;i++){FILE*f=fopen(av[i],"rb");assert(f);vector<array<u32,4>> b(1<<16);size_t n;while((n=fread(b.data(),16,b.size(),f))>0)for(size_t j=0;j<n;j++)if(b[j][3]==lv)v.push_back(pack({b[j][0],b[j][1],b[j][2]}));fclose(f);}
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());printf("distinct leftovers at %u: %zu\n",lv,v.size());fflush(stdout);
 // the data files must hold exactly the number of positions the log reports for every coset
 {map<u32,u64> want,have;ifstream f(av[3]);string l,a,key=" "+to_string(lv)+":";u32 c;while(getline(f,l)){istringstream q(l);q>>a>>c;if(a!="coset")continue;size_t p=l.find(key);want[c]=p==string::npos?0:stoull(l.substr(p+key.size()));}for(u64 k:v)have[k>>36]++;size_t bad=0;u64 sum=0;for(auto&w:want){sum+=w.second;bad+=have[w.first]!=w.second;}printf("logged leftovers %lu, cosets whose data does not match the log: %zu\n",(unsigned long)sum,bad);fflush(stdout);if(bad&&!getenv("TEST"))return 1;}
 if(getenv("TEST")){mt19937_64 r(1);auto P=[&](const E&W){printf("E");for(int j=0;j<36;j++)printf(" %d",W[j]);puts("");};for(int k=0;k<8;k++)for(auto&y:images(elem(unpack(v[r()%v.size()]))))P(elem(y));return 0;}
 const int T=4;atomic<size_t> nx{0};mutex mu;vector<u64> out;vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{vector<u64> my;while(1){size_t a=nx.fetch_add(1<<16);if(a>=v.size())break;for(size_t i=a;i<min(v.size(),a+(1<<16));i++){auto im=images(elem(unpack(v[i])));bool self=false,ok=true,mn=true;for(auto&y:im){u64 k=pack(y);self|=k==v[i];mn&=k>=v[i];}if(!self)abort();if(!mn)continue;for(auto&y:im)if(!binary_search(v.begin(),v.end(),pack(y))){ok=false;break;}if(ok)my.push_back(v[i]);}}
   lock_guard<mutex> l(mu);out.insert(out.end(),my.begin(),my.end());});for(auto&x:th)x.join();
 FILE*fo=fopen(av[2],"wb");for(u64 k:out){auto x=unpack(k);u32 r[4]={x[0],x[1],x[2],lv};fwrite(r,4,4,fo);}fclose(fo);printf("left after images, one per class: %zu\n",out.size());}
