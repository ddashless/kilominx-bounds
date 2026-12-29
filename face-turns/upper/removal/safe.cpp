// Safe cosets of stage A, written separately from recheck/rem.cpp. A coset is a set of full positions w*b, b in stage B.
// Live set of a coset at level k: the b (relative to a stored element) of length 16 for which EVERY k-turn route found so far
// ends in a remainder of length 16. Empty = safe: all its positions take at most k + 15 turns. Children inherit live sets.
// Cosets are kept once per orbit of the 4 symmetries. usage: safe threads open16.txt maxlevel outfile
#include "../geo.h"
#include <parallel/algorithm>
#include <unordered_map>

int main(int ac,char**av){int T=atoi(av[1]);
 Geo g;int A=-1,B=-1;for(int f=0;f<12;f++){auto&v=g.fc[f];if(count(v.begin(),v.end(),15)&&count(v.begin(),v.end(),16)&&count(v.begin(),v.end(),17))A=f;if(count(v.begin(),v.end(),12)&&count(v.begin(),v.end(),13)&&count(v.begin(),v.end(),14))B=f;}assert(A>=0&&B>=0);
 auto adjC=[&](int a,int b){return fabs(dot(g.C[a],g.C[b])-sqrt(5))<1e-6;};
 int a3=-1,b3=-1;vector<int> t2;for(int c=12;c<18;c++)if(!adjC(c,18)&&!adjC(c,19)){if(c<15)b3=c;else a3=c;}else t2.push_back(c);assert(a3>=0&&b3>=0&&t2.size()==4);
 int t1c[3]={18,a3,b3};
 // all 120 symmetries as sticker maps
 vector<array<int,60>> rot60,sy;for(int c=0;c<20;c++){int pr[6][3]={{0,1,2},{1,2,0},{2,0,1},{1,0,2},{0,2,1},{2,1,0}};for(int z=0;z<6;z++){auto&q=pr[z];
   V3 a=g.F[g.cf[0][0]],b=g.F[g.cf[0][1]],d=g.F[g.cf[0][2]];V3 P=g.F[g.cf[c][q[0]]],Q=g.F[g.cf[c][q[1]]],R=g.F[g.cf[c][q[2]]];double det=dot(a,cross(b,d));V3 bd=cross(b,d),da=cross(d,a),ab=cross(a,b);
   auto M=[&](V3 v){double x=dot(v,bd)/det,y=dot(v,da)/det,w=dot(v,ab)/det;V3 r;for(int i=0;i<3;i++)r[i]=x*P[i]+y*Q[i]+w*R[i];return r;};
   array<int,60> s;for(int e=0;e<60;e++)s[e]=g.sid(g.findC(M(g.C[e/3])),g.findF(M(g.F[g.cf[e/3][e%3]])));
   if(z<3)rot60.push_back(s);int fa=g.findF(M(g.F[A])),fb=g.findF(M(g.F[B]));if((fa==A&&fb==B)||(fa==B&&fb==A)){bool id=true;for(int e=0;e<60;e++)id&=s[e]==e;if(id)sy.insert(sy.begin(),s);else sy.push_back(s);}}}
 assert(rot60.size()==60&&sy.size()==4);
 int home[60];for(int x=0;x<60;x++){home[x]=-1;for(int r=0;r<60;r++)if(rot60[r][x]==57)home[x]=r;assert(home[x]>=0);}
 auto rt=[](int L,int k){return L/3*3+(L%3+k)%3;};
 int dj[4][20],dk[4][20],si[4][20];for(int s=0;s<4;s++)for(int i=0;i<20;i++)for(int k=0;k<3;k++)if(sy[s][3*i+k]%3==0){dj[s][i]=sy[s][3*i+k]/3;dk[s][i]=k;si[s][dj[s][i]]=i;}
 auto slotT1=[&](int c){for(int i=0;i<3;i++)if(t1c[i]==c)return i;return -1;};auto slotT2=[&](int c){for(int i=0;i<4;i++)if(t2[i]==c)return i;return -1;};
 // conjugate partition t by symmetry s; returns new t and the rotation used
 auto conj=[&](const int*t,int s,int*o){int i0=si[s][19];int L0=i0==19?57:t[slotT1(i0)];int X=sy[s][rt(L0,dk[s][i0])];int r=home[X];
   for(int i=0;i<4;i++){int c=i<3?t1c[i]:19;int j=dj[s][c];if(j==19)continue;o[slotT1(j)]=rot60[r][sy[s][rt(i<3?t[i]:57,dk[s][c])]];}return r;};
 auto enc=[](const int*t){return (t[0]*57+t[1])*57+t[2];};

 int cub[7]={18,a3,b3,t2[0],t2[1],t2[2],t2[3]};typedef array<u8,20> St;typedef array<u8,60> F;
 auto conjS=[&](const St&g0,const array<int,60>&s,const int*J,const int*K){St o;for(int c=0;c<20;c++)o[J[c]]=s[rt(g0[c],K[c])];auto&r=rot60[home[o[19]]];for(auto&x:o)x=r[x];return o;};
 auto inv_=[&](const F&f){F o;for(int i=0;i<60;i++)o[f[i]]=i;return o;};
 // B: every stage B element of length 16, expanded under inverse and the 4 symmetries. File uses tfilter's corner labels.
 vector<int> fs;for(int f=0;f<12;f++){bool ok=true;for(int c:g.fc[f])ok&=c<12;if(ok)fs.push_back(f);}assert(fs.size()==4);
 int RR=-1;for(int f:fs){int k=0;for(int h:fs)k+=g.adj[f][h];if(k==2&&RR<0)RR=f;}int lab[20],un[20],o_=0;for(int c=12;c<20;c++)lab[c]=c;
 for(int ps=0;ps<2;ps++)for(int c=0;c<12;c++){bool in=false;for(int f:fs)if(f!=RR)in|=count(g.fc[f].begin(),g.fc[f].end(),c)>0;if(in==(ps==0))lab[c]=o_++;}for(int c=0;c<20;c++)un[lab[c]]=c;
 vector<F> gen;set<F> BS;{ifstream f(av[2]);string l;while(getline(f,l)){istringstream z(l);string a;z>>a;int fc=0,pw=0;if(a=="M")z>>fc>>pw;F x;for(int i=0;i<60;i++)x[i]=i;for(int i=0;i<36;i++){int v;z>>v;x[3*un[i/3]+i%3]=3*un[v/3]+v%3;}
   if(a=="M"){bool hit=false;for(auto&m:g.mv)if(m.face==fc&&m.pw==pw){hit=true;for(int i=0;i<60;i++)assert(m.p[i]==x[i]);}assert(hit);continue;}
   for(auto y:{x,inv_(x)})for(auto&s:sy){F c;for(int i=0;i<60;i++)c[s[i]]=s[y[i]];for(int i=36;i<60;i++)assert(c[i]==i);BS.insert(c);}}}
 vector<F> BB(BS.begin(),BS.end());printf("B elements %zu\n",BB.size());fflush(stdout);

 const int NB=BB.size();assert(NB<=320);typedef bitset<320> Bs;typedef array<u8,12> E12;auto e12=[&](const F&f){E12 a;for(int c=0;c<12;c++)a[c]=f[3*c];return a;};
 map<E12,int> bi;for(int i=0;i<NB;i++)bi[e12(BB[i])]=i;
 int pb[4][320];for(int s=0;s<4;s++)for(int i=0;i<NB;i++){F c;for(int k=0;k<60;k++)c[sy[s][k]]=sy[s][BB[i][k]];pb[s][i]=bi.at(e12(c));}
 // x -> pairs (b,b') with x*b = b'
 struct H12{size_t operator()(const E12&a)const{u64 x=0,y=0;memcpy(&x,&a,8);memcpy(&y,&a[8],4);x=(x*0x9E3779B97F4A7C15ull)^(y*0xC2B2AE3D27D4EB4Full);return x^x>>31;}};
 unordered_map<E12,vector<pair<short,short>>,H12> Q;for(int i=0;i<NB;i++){F v=inv_(BB[i]);for(int j=0;j<NB;j++){F x;for(int k=0;k<60;k++)x[k]=BB[j][v[k]];Q[e12(x)].push_back({(short)i,(short)j});}}
 printf("quotients %zu\n",Q.size());
 // interned live sets, each with its 4 conjugates
 const u32 CAP=1<<24;vector<Bs> SB(CAP);vector<array<u32,4>> SC(CAP);atomic<u32> ns{0};unordered_map<Bs,u32> SM;mutex sm;
 auto raw=[&](const Bs&b){auto it=SM.find(b);if(it!=SM.end())return it->second;u32 i=ns++;assert(i<CAP);SB[i]=b;SM[b]=i;return i;};
 auto intern=[&](const Bs&b){lock_guard<mutex> l(sm);auto it=SM.find(b);if(it!=SM.end())return it->second;u32 id[4];Bs im[4];for(int s=0;s<4;s++){for(int i=0;i<NB;i++)if(b[i])im[s][pb[s][i]]=1;id[s]=raw(im[s]);}
   for(int q=0;q<4;q++)for(int s=0;s<4;s++){Bs z;for(int i=0;i<NB;i++)if(im[q][i])z[pb[s][i]]=1;SC[id[q]][s]=SM.at(z);}return id[0];};
 Bs none,full_;for(int i=0;i<NB;i++)full_[i]=1;u32 zero=intern(none),one=intern(full_);assert(zero==0);
 struct Rec{u64 key;E12 f;u32 set;};
 auto key=[&](const St&s){u64 k=0;for(int i=0;i<7;i++)k=k<<6|s[cub[i]];return k;};
 auto toSt=[&](const Rec&r){St s;for(int c=0;c<12;c++)s[c]=r.f[c];s[19]=57;for(int i=0;i<7;i++)s[cub[i]]=r.key>>(6*(6-i))&63;return s;};
 auto hh=[](u64 k){k*=0x9E3779B97F4A7C15ull;return k^k>>32;};
 struct Set{vector<u64> t;u64 m;};auto build=[&](const vector<vector<Rec>*>&v){size_t n=0;for(auto*x:v)n+=x->size();size_t z=16;while(z<2*n)z*=2;Set S{vector<u64>(z,~0ull),z-1};
   for(auto*x:v){vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(size_t i=t;i<x->size();i+=T){u64 k=(*x)[i].key;for(u64 h=hh(k)&S.m;;h=(h+1)&S.m){u64 e=~0ull;if(__atomic_compare_exchange_n(&S.t[h],&e,k,false,__ATOMIC_RELAXED,__ATOMIC_RELAXED)||e==k)break;}}});for(auto&y:th)y.join();}return S;};
 auto has=[&](const Set&S,u64 k){for(u64 h=hh(k)&S.m;;h=(h+1)&S.m){if(S.t[h]==k)return true;if(S.t[h]==~0ull)return false;}};
 auto orbit=[&](const St&s){set<u64> o;for(int q=0;q<4;q++)o.insert(key(conjS(s,sy[q],dj[q],dk[q])));return o.size();};
 St id;for(int c=0;c<20;c++)id[c]=3*c;Rec r0;r0.key=key(id);for(int c=0;c<12;c++)r0.f[c]=3*c;r0.set=one;vector<Rec> pr,cu{r0};auto t0=chrono::steady_clock::now();
 int ML=atoi(av[3]);for(int L=1;L<=ML;L++){Set old=build({&pr,&cu});vector<Rec>().swap(pr);const int NP=L>=7?atoi(av[5]):1;u64 cos=0,safe=0,wide=0,cand=0;vector<Rec> nx;FILE*fo=L==ML?fopen(av[4],"wb"):0;
  for(int p=0;p<NP;p++){vector<vector<Rec>> out(T);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{auto&o=out[t];for(size_t i=t;i<cu.size();i+=T){St a=toSt(cu[i]);for(auto&m:g.mv){St b;for(int c=0;c<20;c++)b[c]=m.p[a[c]];
       St im[4];u64 k[4],mn=~0ull;for(int q=0;q<4;q++){St y;y.fill(255);auto&s=sy[q];auto X=s[rt(b[si[q][19]],dk[q][si[q][19]])];auto&r=rot60[home[X]];for(int j=0;j<8;j++){int c=j<7?cub[j]:19;y[dj[q][c]]=r[s[rt(b[c],dk[q][c])]];}k[q]=key(y);mn=min(mn,k[q]);}
       if(NP>1&&(hh(mn)>>40)%NP!=(u64)p)continue;if(has(old,mn))continue;
       for(int q=0;q<4;q++)if(k[q]==mn){St y=conjS(b,sy[q],dj[q],dk[q]);Rec r;r.key=mn;for(int c=0;c<12;c++)r.f[c]=y[c];r.set=SC[cu[i].set][q];o.push_back(r);}}}});for(auto&x:th)x.join();
   vector<Rec> c;size_t n=0;for(auto&o:out)n+=o.size();c.reserve(n);for(auto&o:out){c.insert(c.end(),o.begin(),o.end());vector<Rec>().swap(o);}cand+=n;
   __gnu_parallel::sort(c.begin(),c.end(),[](const Rec&a,const Rec&b){return a.key<b.key;},__gnu_parallel::quicksort_tag(T));
   vector<size_t> cut(T+1);for(int t=0;t<=T;t++){size_t i=n*t/T;while(i>0&&i<n&&c[i].key==c[i-1].key)i++;cut[t]=i;}
   vector<vector<Rec>> res(T);atomic<u64> aw{0},as{0},ac{0};th.clear();for(int t=0;t<T;t++)th.emplace_back([&,t]{u64 w=0,sf=0,cc=0;for(size_t i=cut[t];i<cut[t+1];){size_t j=i;while(j<n&&c[j].key==c[i].key)j++;bool dead=false;for(size_t k=i;k<j;k++)dead|=c[k].set==0;Rec r=c[i];
       if(!dead){Bs Lv=SB[r.set];bool ch=false;u8 iv[60];F ei;for(size_t k=i+1;k<j&&Lv.any();k++){if(c[k].f==r.f){if(c[k].set!=r.set){Lv&=SB[c[k].set];ch=true;}continue;}
           for(int z=0;z<12;z++)for(int q=0;q<3;q++)iv[rt(c[k].f[z],q)]=rt(3*z,q);E12 x;for(int z=0;z<12;z++)x[z]=iv[r.f[z]]; // x = e_k^-1 e_1
           Bs nw;auto it=Q.find(x);if(it!=Q.end()){auto&S2=SB[c[k].set];for(auto&pq:it->second)if(Lv[pq.first]&&S2[pq.second])nw[pq.first]=1;}Lv=nw;ch=true;}
         if(ch)r.set=intern(Lv);dead=r.set==0;}
       if(dead)r.set=0;int ob=orbit(toSt(r));cc+=1;w+=ob;if(dead)sf+=ob;res[t].push_back(r);i=j;}aw+=w;as+=sf;ac+=cc;});for(auto&x:th)x.join();
   vector<Rec>().swap(c);cos+=ac;wide+=aw;safe+=as;if(L<ML)for(auto&r:res)nx.insert(nx.end(),r.begin(),r.end());else for(auto&r:res)for(auto&e:r){u64 v=e.key|(u64)(e.set==0)<<63;if(v>>63)fwrite(&v,8,1,fo);}}
  if(fo)fclose(fo);printf("level %d: orbits %lu cosets %lu safe %lu (%.3f%%) candidates %lu live sets %u t=%.0f\n",L,cos,wide,safe,100.*safe/wide,cand,(u32)ns,chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);pr.swap(cu);cu.swap(nx);}
}
