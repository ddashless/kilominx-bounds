// Independent stage B solver: meet in the middle, no cosets, no closure. Moves come from check.py's model.
// usage: mitm file threads minutes ; prints "tag word..." (first applied first) taking solved to the target element
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
#include <sys/mman.h>
using namespace std;typedef unsigned char u8;typedef uint64_t u64;typedef array<u8,12> A;
const int LG=getenv("LG")?atoi(getenv("LG")):28;const u64 SL=1ull<<LG;u64*H;u8 mv[16][36],iv[16][36];int fc[16],wt[16];const int D=getenv("D")?atoi(getenv("D")):10;vector<int> nx[17];
static u64 hs(const A&a){u64 x,y=0;memcpy(&x,&a,8);memcpy(&y,a.data()+8,4);x=(x*0x9E3779B97F4A7C15ull)^(y*0xC2B2AE3D27D4EB4Full);x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;x*=0x94D049BB133111EBull;x^=x>>29;return x|1024;}
static A ap(const A&a,const u8*m){A b;for(int i=0;i<12;i++)b[i]=m[a[i]];return b;}
static bool ins(const A&a,int d){u64 h=hs(a),k=h&~15ull;for(u64 i=h>>(64-LG);;i=(i+1)&(SL-1)){u64 v=__atomic_load_n(&H[i],__ATOMIC_RELAXED);if(!v){u64 e=0;if(__atomic_compare_exchange_n(&H[i],&e,k|d,false,__ATOMIC_RELAXED,__ATOMIC_RELAXED))return true;v=e;}if((v&~15ull)==k)return false;}}
static int get(const A&a){u64 h=hs(a),k=h&~15ull;for(u64 i=h>>(64-LG);;i=(i+1)&(SL-1)){u64 v=H[i];if(!v)return 99;if((v&~15ull)==k)return v&15;}}
vector<u8> P[2];int pc[2][5]={{0,2,4,6,8},{1,3,5,7,9}};static size_t pi_(const A&a,int z){size_t x=0;for(int k=0;k<5;k++)x=x*36+a[pc[z][k]];return x;}
int main(int c,char**v){int T=atoi(v[2]);double lim=atof(v[3])*60;ifstream f(v[1]);string s;vector<pair<string,A>> tg;int n=0;while(f>>s){if(s=="M"){int w;f>>fc[n]>>w;wt[n]=(w==1||w==4)?1:2;for(int i=0;i<36;i++){int x;f>>x;mv[n][i]=x;iv[n][x]=i;}n++;}else{A a;for(int i=0;i<36;i++){int x;f>>x;if(i%3==0)a[i/3]=x;}tg.push_back({s,a});}}assert(n==16);
 A id;for(int i=0;i<12;i++)id[i]=3*i;for(int a=0;a<17;a++)for(int b=0;b<16;b++){if(a<16){if(fc[a]==fc[b])continue;bool cm=true;for(int i=0;i<36;i++)cm&=mv[a][mv[b][i]]==mv[b][mv[a][i]];if(cm&&fc[b]<fc[a])continue;}nx[a].push_back(b);}
 H=(u64*)mmap(0,SL*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(H,SL*8,MADV_HUGEPAGE);
 for(int z=0;z<2;z++){P[z].assign(60466176,99);P[z][pi_(id,z)]=0;vector<A> cur{id};for(int d=1;cur.size();d++){vector<A> n2;for(auto&a:cur)for(int m=0;m<16;m++)if(wt[m]==1){A b=ap(a,mv[m]);u8&q=P[z][pi_(b,z)];if(q==99){q=d;n2.push_back(b);}}cur.swap(n2);}}
 vector<A> cur{id};ins(id,0);printf("# levels 1");for(int d=1;d<=D;d++){vector<vector<A>> o(T);vector<u64> ct(T);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(size_t i=t;i<cur.size();i+=T)for(int m=0;m<16;m++)if(wt[m]==1){A b=ap(cur[i],mv[m]);if(ins(b,d)){ct[t]++;if(d<D)o[t].push_back(b);}}});for(auto&x:th)x.join();u64 q=0;cur.clear();for(int t=0;t<T;t++){q+=ct[t];cur.insert(cur.end(),o[t].begin(),o[t].end());vector<A>().swap(o[t]);}printf(" %lu",q);}puts("");fflush(stdout);vector<A>().swap(cur);
 atomic<size_t> ix{0};mutex mu;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{while(1){size_t i=ix++;if(i>=tg.size()||el()>lim)break;double b0=el();vector<int> w;
   // target W; undo the last moves: W -> W*m^-1 (apply inverse move), until within 8 of solved
   auto fin=[&](A a){int d=get(a);while(d){int m=0;for(;m<16;m++)if(wt[m]==1){A b=ap(a,mv[m]);if(get(b)==d-1){a=b;break;}}if(m==16)return false;w.push_back(m);d--;}return a==id;};
   auto dfs=[&](auto&&self,const A&a,int rem,int last)->bool{ if(rem<=D){if(get(a)>rem)return false;size_t z=w.size();if(fin(a))return true;w.resize(z);return false;}
     for(int m:nx[last]){A b=ap(a,mv[m]);int r=rem-wt[m];if(P[0][pi_(b,0)]>r||P[1][pi_(b,1)]>r)continue;w.push_back(m);if(self(self,b,r,m))return true;w.pop_back();}return false;};
   int L=getenv("L0")?atoi(getenv("L0")):D,LM=getenv("LM")?atoi(getenv("LM")):23;bool ok=false;for(;L<=LM&&!ok;L++){w.clear();ok=dfs(dfs,tg[i].second,L,16);}
   lock_guard<mutex> l(mu);printf("%s %zu %.1f %d",tg[i].first.c_str(),i,el()-b0,ok?[&]{int q=0;for(int m:w)q+=wt[m];return q;}():-1);if(ok)for(int m:w)printf(" %d",m);puts("");fflush(stdout);}});for(auto&x:th)x.join();printf("# done of %zu at %.0f s\n",tg.size(),el());}
