// down: every leftover coset at level 10 (U.sp): up to 8 starts of routes down (4 parents x 2), all routes below them, until the live set is empty.
// usage: down threads open16.txt 6 outprefix 1 chunks first last. Needs t/le9 t/le8 L7.sp  U.sp
// desc: routes down from leftover cosets at level 10. SAFE SEARCH PART copied from safe.cpp, table part from views.cpp
// Safe cosets of stage A, written separately from recheck/rem.cpp. A coset is a set of full positions w*b, b in stage B.
// Live set of a coset at level k: the b (relative to a stored element) of length 16 for which EVERY k-turn route found so far
// ends in a remainder of length 16. Empty = safe: all its positions take at most k + 15 turns. Children inherit live sets.
// Cosets are kept once per orbit of the 4 symmetries. usage: safe threads open16.txt maxlevel outfile
#include "../geo.h"
#include <parallel/algorithm>
#include <unordered_map>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
static const int ROWS=48*45*42;static const size_t PB=ROWS*5+8;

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

 vector<int> canS(57*57*57,-1),canR(57*57*57),pid(57*57*57,-1);vector<array<int,3>> part;vector<int> orb;size_t tot=0;
 for(int x=0;x<57*57*57;x++){int t[3]={x/3249,x/57%57,x%57};if(t[0]/3==t[1]/3||t[1]/3==t[2]/3||t[0]/3==t[2]/3)continue;int best=1<<30;set<int> ob;for(int s=0;s<4;s++){int o[3];int r=conj(t,s,o);int e=enc(o);ob.insert(e);if(e<best)best=e,canS[x]=s,canR[x]=r;}
   if(best==x){pid[x]=part.size();part.push_back({t[0],t[1],t[2]});orb.push_back(ob.size());tot+=ob.size();}else pid[x]=pid[best];assert(pid[x]>=0);}
 assert(tot==19*3*54*51);size_t NP=part.size();printf("partitions %zu, %.2f GB per level\n",NP,NP*PB/1e9);
 // row ids
 vector<int> rid(48*48*48,-1);vector<array<u8,3>> row;vector<u64> val;for(int a=0;a<48;a++)for(int b=0;b<48;b++)for(int c=0;c<48;c++)if(a/3!=b/3&&b/3!=c/3&&a/3!=c/3){rid[(a*48+b)*48+c]=row.size();row.push_back({(u8)a,(u8)b,(u8)c});val.push_back(((1ull<<48)-1)&~(7ull<<a/3*3)&~(7ull<<b/3*3)&~(7ull<<c/3*3));}
 assert((int)row.size()==ROWS);
 auto loc=[&](const array<int,3>&t,int*L){/*sticker->local*/int n=0;for(int c=0;c<20;c++){bool u=c==19||c==t[0]/3||c==t[1]/3||c==t[2]/3;for(int k=0;k<3;k++)L[3*c+k]=u?-1:3*n+k;if(!u)n++;}assert(n==16);};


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
 const u32 CAP=1<<18;vector<Bs> SB(CAP);vector<array<u32,4>> SC(CAP);atomic<u32> ns{0};unordered_map<Bs,u32> SM;mutex sm;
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
 int ML=atoi(av[3]);for(int L=1;L<=ML;L++){Set old=build({&pr,&cu});vector<Rec>().swap(pr);const int NP=L>=7?atoi(av[5]):1;u64 cos=0,safe=0,wide=0,cand=0;vector<Rec> nx;FILE*fo=0;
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
   vector<Rec>().swap(c);cos+=ac;wide+=aw;safe+=as;if(1)for(auto&r:res)nx.insert(nx.end(),r.begin(),r.end());else for(auto&r:res)for(auto&e:r){u64 v=e.key|(u64)(e.set==0)<<63;if(v>>63)fwrite(&v,8,1,fo);}}
  if(fo)fclose(fo);printf("level %d: orbits %lu cosets %lu safe %lu (%.3f%%) candidates %lu live sets %u t=%.0f\n",L,cos,wide,safe,100.*safe/wide,cand,(u32)ns,chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);pr.swap(cu);cu.swap(nx);}

 vector<Rec>().swap(pr);const u64 HM=(1ull<<27)-1;vector<u32> HT(HM+1,~0u);for(u32 i=0;i<cu.size();i++){u64 h=hh(cu[i].key)&HM;while(HT[h]!=~0u)h=(h+1)&HM;HT[h]=i;}
 Rec*cuP=0;u32*HTP=0;size_t cuN=0;auto find6=[&](u64 k)->const Rec*{for(u64 h=hh(k)&HM;HTP[h]!=~0u;h=(h+1)&HM)if(cuP[HTP[h]].key==k)return &cuP[HTP[h]];return 0;};
 int isy[4];for(int a=0;a<4;a++)for(int b=0;b<4;b++){bool ok=true;for(int i=0;i<60;i++)ok&=sy[b][sy[a][i]]==i;if(ok)isy[a]=b;}
 const u64 M39=(1ull<<39)-1;vector<array<int8_t,60>> PL(NP);for(size_t P=0;P<NP;P++){int L[60];loc(part[P],L);for(int i=0;i<60;i++)PL[P][i]=L[i];}
 // place of a coset in the tables
 struct Pl{size_t P;int r,bit;};auto place=[&](const St&s0){int o[20];for(int c=12;c<20;c++)o[c]=s0[c];int q[3]={o[18],o[a3],o[b3]};int x=enc(q);int s=canS[x];if(s){int z[20];for(int c=12;c<20;c++)z[dj[s][c]]=sy[s][rt(o[c],dk[s][c])];auto&r=rot60[home[z[19]]];for(int c=12;c<20;c++)o[c]=r[z[c]];}
   Pl p;p.P=pid[x];auto&L=PL[p.P];p.r=rid[(L[o[t2[0]]]*48+L[o[t2[1]]])*48+L[o[t2[2]]]];p.bit=__builtin_popcountll(val[p.r]&((1ull<<L[o[t2[3]]])-1));return p;};
 auto mp=[&](const char*n){int fd=open(n,O_RDONLY);assert(fd>=0);size_t z=lseek(fd,0,SEEK_END);const u8*p=(const u8*)mmap(0,z,PROT_READ,MAP_SHARED,fd,0);assert(p!=MAP_FAILED);madvise((void*)p,z,MADV_RANDOM);return p;};
 const int WR=(ROWS+63)/64;struct Sp{const u64*off,*nz;const u32*rk;const u8*rw;};auto sp=[&](const char*n){const u8*p=mp(n);Sp s;s.off=(const u64*)p;s.nz=s.off+NP+1;s.rk=(const u32*)(s.nz+NP*WR);s.rw=(const u8*)(s.rk+NP*WR);return s;};
 auto rowS=[&](const Sp&s,size_t P,int r)->u64{size_t i=P*WR+(r>>6);u64 w=s.nz[i],b=1ull<<(r&63);if(!(w&b))return 0;u64 x;memcpy(&x,s.rw+5*(s.off[P]+s.rk[i]+__builtin_popcountll(w&(b-1))),8);return x&M39;};
 auto huge=[&](const void*p,size_t z){u8*q=(u8*)mmap(0,z+(2<<20),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);assert(q!=MAP_FAILED);madvise(q,z,MADV_HUGEPAGE);size_t B=1<<24;atomic<size_t> ix{0};vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{for(size_t a;(a=ix.fetch_add(B))<z;)memcpy(q+a,(const u8*)p+a,min(B,z-a));});for(auto&x:th)x.join();return q;};
 {Rec*q=(Rec*)huge(cu.data(),cu.size()*sizeof(Rec));cuN=cu.size();vector<Rec>().swap(cu);cuP=q;}{u32*q=(u32*)huge(HT.data(),HT.size()*4);vector<u32>().swap(HT);HTP=q;}
 Sp S7=sp("L7.sp"),SU=sp("U.sp");{size_t z=8*(NP+1)+12*NP*WR+5*S7.off[NP]+3;const u8*q=huge(S7.off,z);S7.off=(const u64*)q;S7.nz=S7.off+NP+1;S7.rk=(const u32*)(S7.nz+NP*WR);S7.rw=(const u8*)(S7.rk+NP*WR);}
 int im_[48];for(int a=0;a<48;a++)for(int b=0;b<48;b++)if(g.mv[a].face==g.mv[b].face&&g.mv[a].pw+g.mv[b].pw==5)im_[a]=b;

 // level 6 cosets as a sparse table, from the records in memory
 vector<u64> o6(NP+1,0),z6(NP*WR,0);vector<u32> k6(NP*WR,0);vector<u8> r6;{vector<vector<u64>> ad(T);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(size_t i=t;i<cuN;i+=T){St a=toSt(cuP[i]);u64 u[4];for(int q=0;q<4;q++){Pl p=place(conjS(a,sy[q],dj[q],dk[q]));u[q]=((u64)p.P*ROWS+p.r)<<6|p.bit;bool d=false;for(int w=0;w<q;w++)d|=u[w]==u[q];if(!d)ad[t].push_back(u[q]);}}});for(auto&x:th)x.join();
  vector<u64> A6;for(auto&x:ad){A6.insert(A6.end(),x.begin(),x.end());vector<u64>().swap(x);}__gnu_parallel::sort(A6.begin(),A6.end(),__gnu_parallel::quicksort_tag(T));
  size_t rows=0,i=0;for(size_t P=0;P<NP;P++){size_t in=0;for(int w=0;w<WR;w++){k6[P*WR+w]=in;while(i<A6.size()&&(A6[i]>>6)/ROWS==P&&(int)((A6[i]>>6)%ROWS)>>6==w){int r=(A6[i]>>6)%ROWS;u64 m=0;u64 k=A6[i]>>6;while(i<A6.size()&&A6[i]>>6==k)m|=1ull<<(A6[i++]&63);z6[P*WR+w]|=1ull<<(r&63);r6.resize(5*rows+5);memcpy(&r6[5*rows],&m,5);rows++;in++;}}o6[P+1]=rows;}assert(i==A6.size());r6.resize(5*rows+3);printf("level 6 table: %zu rows, %zu bits\n",rows,A6.size());}
 Sp S6{o6.data(),(u64*)huge(z6.data(),8*z6.size()),(u32*)huge(k6.data(),4*k6.size()),huge(r6.data(),r6.size())};vector<u64>().swap(z6);vector<u32>().swap(k6);vector<u8>().swap(r6);auto inS=[&](const Sp&s,const Pl&p){return rowS(s,p.P,p.r)>>p.bit&1;};
 // number of leftover cosets before each partition
 vector<u64> of(NP+1,0);{atomic<size_t> ix{0};vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{for(size_t P;(P=ix++)<NP;){const u8*q=SU.rw+5*SU.off[P];size_t n=SU.off[P+1]-SU.off[P];u64 k=0;for(size_t i=0;i<n;i++){u64 x;memcpy(&x,q+5*i,8);k+=__builtin_popcountll(x&M39);}of[P+1]=k;}});for(auto&x:th)x.join();for(size_t P=0;P<NP;P++)of[P+1]+=of[P];}
 printf("leftover cosets (orbits) %lu\n",of[NP]);
 int CH=atoi(av[6]),c0=atoi(av[7]),c1=atoi(av[8]);const int KP=4;vector<size_t> cb(CH+1,NP);cb[0]=0;for(int c=1;c<CH;c++)cb[c]=lower_bound(of.begin(),of.end(),of[NP]/CH*c)-of.begin();
 struct C4{u8 s[4];};auto expand=[&](size_t P,vector<C4>&v){v.clear();v.reserve(of[P+1]-of[P]);int inv[48];for(int z=0;z<60;z++)if(PL[P][z]>=0)inv[(int)PL[P][z]]=z;for(int r=0;r<ROWS;r++){u64 w=rowS(SU,P,r);if(!w)continue;u64 x=_pdep_u64(w,val[r]);while(x){int e=__builtin_ctzll(x);x&=x-1;v.push_back({{(u8)inv[row[r][0]],(u8)inv[row[r][1]],(u8)inv[row[r][2]],(u8)inv[e]}});}}assert(v.size()==of[P+1]-of[P]);};
 // cosets of partition t seen through a move sequence: target partition and maps of the four side corners
 struct Mp{size_t P;u8 f[4][60];int pm[4];};auto mk=[&](const array<int,3>&t,const u8*pe,Mp&o){int q[3];for(int i=0;i<3;i++)q[i]=pe[t[i]];int x=enc(q),s=canS[x];o.P=pid[x];auto&r=rot60[canR[x]];for(int i=0;i<4;i++){int c=t2[i];o.pm[i]=slotT2(dj[s][c]);for(int l=0;l<60;l++)o.f[i][l]=PL[o.P][r[sy[s][rt(pe[l],dk[s][c])]]];}};
 size_t PP=(NP+KP-1)/KP;u8*TB=(u8*)mmap(0,PP*PB+4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);assert(TB!=MAP_FAILED);madvise(TB,PP*PB,MADV_HUGEPAGE);
 auto load=[&](const char*n,size_t lo,size_t hi){int fd=open(n,O_RDONLY);assert(fd>=0);atomic<size_t> ix{lo};vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{for(size_t a;(a=ix.fetch_add(16))<hi;){size_t b=min(hi,a+16),n=(b-a)*PB,o=0;while(o<n){ssize_t k=pread(fd,TB+(a-lo)*PB+o,n-o,a*PB+o);assert(k>0);o+=k;}}});for(auto&x:th)x.join();close(fd);};
 auto probe=[&](const Mp&M,const C4&c,size_t lo){int y[4];for(int i=0;i<4;i++)y[M.pm[i]]=M.f[i][c.s[i]];int rr=rid[(y[0]*48+y[1])*48+y[2]];int b=__builtin_popcountll(val[rr]&((1ull<<y[3])-1));return TB[(M.P-lo)*PB+5*(size_t)rr+(b>>3)]>>(b&7)&1;};
 auto par=[&](size_t a,size_t b,auto fn){atomic<size_t> ix{a};vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&]{for(size_t P;(P=ix++)<b;)fn(P);});for(auto&x:th)x.join();};
 struct Rt{u8 a[4];u8 g[4][2];};
 for(int ch=c0;ch<c1;ch++){if(access((string(av[4])+"."+to_string(ch)+".ok").c_str(),F_OK)==0)continue;auto t1=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t1).count();};size_t A0=cb[ch],A1=cb[ch+1];u64 n=of[A1]-of[A0];vector<Rt> V(n);memset(V.data(),255,n*sizeof(Rt));
  for(int k=0;k<KP;k++){size_t lo=k*PP,hi=min(NP,lo+PP);load("t/le9",lo,hi);par(A0,A1,[&](size_t P){static thread_local vector<C4> v;expand(P,v);Rt*R=&V[of[P]-of[A0]];int o0=P*7%48;Mp M;for(int z=0;z<48;z++){int m=(z+o0)%48;mk(part[P],g.mv[im_[m]].p,M);if(M.P<lo||M.P>=hi)continue;for(size_t i=0;i<v.size();i++){auto&r=R[i];if(r.a[min(k+1,3)]!=255)continue;if(probe(M,v[i],lo))for(int j=0;j<4;j++)if(r.a[j]==255){r.a[j]=m;break;}}}});}
  double e1_=el();
  for(int k=0;k<KP;k++){size_t lo=k*PP,hi=min(NP,lo+PP);load("t/le8",lo,hi);int cp=min(k,1);par(A0,A1,[&](size_t P){static thread_local vector<C4> v;static thread_local vector<u32> bk[48];expand(P,v);Rt*R=&V[of[P]-of[A0]];for(auto&b:bk)b.clear();for(size_t i=0;i<v.size();i++)for(int j=0;j<4;j++)if(R[i].a[j]!=255)bk[R[i].a[j]].push_back(i<<2|j);
     Mp M;alignas(64) u8 pe[64];for(int m=0;m<48;m++)if(bk[m].size()){int o0=(P+m)*11%48;for(int z=0;z<48;z++){int m2=(z+o0)%48;if(g.mv[m2].face==g.mv[m].face)continue;for(int l=0;l<60;l++)pe[l]=g.mv[im_[m2]].p[g.mv[im_[m]].p[l]];mk(part[P],pe,M);if(M.P<lo||M.P>=hi)continue;
        for(u32 e:bk[m]){auto&G=R[e>>2].g[e&3];if(G[cp]!=255)continue;if(probe(M,v[e>>2],lo)){if(G[0]==255)G[0]=m2;else G[1]=m2;}}}}});}
  double e2_=el();madvise(TB,PP*PB,MADV_DONTNEED);
  atomic<u64> ls{0},lw{0},l11{0},w11{0},noG{0},nr{0};mutex mu;string fn=string(av[4])+"."+to_string(ch);FILE*fo=fopen(fn.c_str(),"wb");
  par(A0,A1,[&](size_t P){static thread_local vector<C4> v;expand(P,v);Rt*R=&V[of[P]-of[A0]];vector<u64> out;u64 rts=0;auto&pt=part[P];
   for(size_t i=0;i<v.size();i++){St c;c.fill(0);c[19]=57;c[18]=pt[0];c[a3]=pt[1];c[b3]=pt[2];for(int k=0;k<4;k++)c[t2[k]]=v[i].s[k];auto&r=R[i];if(r.a[0]==255){l11++;w11+=orb[P];continue;}
    Bs L;St e1;bool dead=false,first=true;int wd[4];
    auto rec=[&](auto&&self,const St&h,int lev)->void{if(lev==6){u64 mn=~0ull;int q0=0;for(int q=0;q<4;q++){u64 k=key(conjS(h,sy[q],dj[q],dk[q]));if(k<mn)mn=k,q0=q;}const Rec*Rc=find6(mn);assert(Rc);St y=toSt(*Rc);int q1=isy[q0];St e=conjS(y,sy[q1],dj[q1],dk[q1]);for(int z=12;z<20;z++)assert(e[z]==h[z]);const Bs&S=SB[SC[Rc->set][q1]];
        for(int d=3;d>=0;d--)for(auto&z:e)z=g.mv[wd[d]].p[z];for(int z=12;z<20;z++)assert(e[z]==c[z]);rts++;if(first){e1=e;L=S;first=false;}else if(e==e1)L&=S;else{u8 iv[60];for(int z=0;z<12;z++)for(int k=0;k<3;k++)iv[rt(e[z],k)]=rt(3*z,k);E12 X;for(int z=0;z<12;z++)X[z]=iv[e1[z]];
          Bs nw;auto it=Q.find(X);if(it!=Q.end())for(auto&pq:it->second)if(L[pq.first]&&S[pq.second])nw[pq.first]=1;L=nw;}
        if(L.none())dead=true;return;}
      const Sp&sq=lev==8?S7:S6;int o0=(i*13+lev)%48;Pl pl[48];for(int z=0;z<48;z++){St y;auto&I=g.mv[im_[z]];for(int k=12;k<20;k++)y[k]=I.p[h[k]];pl[z]=place(y);_mm_prefetch(&sq.nz[pl[z].P*WR+(pl[z].r>>6)],_MM_HINT_T0);}
      for(int z=0;z<48&&!dead;z++){int m=(z+o0)%48;if(!inS(sq,pl[m]))continue;St y;auto&I=g.mv[im_[m]];for(int k=0;k<12;k++)y[k]=0;for(int k=12;k<20;k++)y[k]=I.p[h[k]];wd[10-lev]=m;self(self,y,lev-1);}};
    bool any=false;for(int k=0;k<2&&!dead;k++)for(int j=0;j<4&&!dead;j++){if(r.a[j]==255||r.g[j][k]==255)continue;any=true;wd[0]=r.a[j];wd[1]=r.g[j][k];St y=c;auto&I=g.mv[im_[wd[0]]];auto&J=g.mv[im_[wd[1]]];for(int q=12;q<20;q++)y[q]=J.p[I.p[c[q]]];rec(rec,y,8);}
    if(!any)noG++;if(!dead){lw+=orb[P];out.push_back(key(c));}}
   nr+=rts;ls+=out.size();if(out.size()){lock_guard<mutex> l(mu);fwrite(out.data(),8,out.size(),fo);}});
  fclose(fo);printf("chunk %d/%d cosets %lu left %lu (weighted %lu) level11 %lu (weighted %lu) noroute %lu routes %.2f t %.0f %.0f %.0f\n",ch,CH,n,(u64)ls,(u64)lw,(u64)l11,(u64)w11,(u64)noG,(double)nr/n,e1_,e2_,el());fflush(stdout);{ofstream k(fn+".ok");k<<n<<" "<<ls<<" "<<w11<<"\n";}}
}
