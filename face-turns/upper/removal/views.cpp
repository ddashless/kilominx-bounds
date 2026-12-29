// For full positions w*b (w a stage A coset at level 10, b a stage B element of length 16): is some other view within 9?
// A view is one of the 30 adjacent face pairs, on the position or on its inverse. One view within 9 gives 9 + 16 = 25.
// usage: views threads lev9bitmap open16.txt (test N | pilot N [seed] | file from left.cpp: 20-byte element + live set, only live b are tested). Setup copied from regions.cpp.
#include "../geo.h"
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
static const int ROWS=48*45*42;static const size_t PB=ROWS*5+8;
int main(int ac,char**av){int T=atoi(av[1]);string f10=av[2];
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


 const u64 M39=(1ull<<39)-1;int cub[7]={18,a3,b3,t2[0],t2[1],t2[2],t2[3]};typedef array<u8,20> St;
 auto conjS=[&](const St&g0,const array<int,60>&s,const int*J,const int*K){St o;o.fill(255);for(int c=0;c<20;c++)if(g0[c]!=255)o[J[c]]=s[rt(g0[c],K[c])];assert(o[19]!=255);auto&r=rot60[home[o[19]]];for(auto&x:o)if(x!=255)x=r[x];return o;};
 int fd=open(f10.c_str(),O_RDONLY);assert(fd>=0);const u8*R=(const u8*)mmap(0,NP*PB,PROT_READ,MAP_SHARED,fd,0);madvise((void*)R,NP*PB,MADV_RANDOM);
 vector<array<int8_t,60>> PL(NP);for(size_t P=0;P<NP;P++){int L[60];loc(part[P],L);for(int i=0;i<60;i++)PL[P][i]=L[i];}
 auto within=[&](const St&o0){St o=o0;int q[3]={o[18],o[a3],o[b3]};int x=enc(q);int s=canS[x];if(s)o=conjS(o,sy[s],dj[s],dk[s]);size_t P=pid[x];assert(o[18]==part[P][0]&&o[a3]==part[P][1]&&o[b3]==part[P][2]);
   auto&L=PL[P];int r=rid[(L[o[t2[0]]]*48+L[o[t2[1]]])*48+L[o[t2[2]]]];int e=L[o[t2[3]]];int bit=__builtin_popcountll(val[r]&((1ull<<e)-1));return R[P*PB+5*(size_t)r+(bit>>3)]>>(bit&7)&1;};
 struct Rg{array<int,60> s;int J[20],K[20];vector<int> cubs;};vector<Rg> rg;set<vector<int>> seen;
 for(auto&s:rot60){Rg r;r.s=s;for(int i=0;i<20;i++)for(int k=0;k<3;k++)if(s[3*i+k]%3==0){r.J[i]=s[3*i+k]/3;r.K[i]=k;}for(int c=0;c<20;c++)if(r.J[c]>=12)r.cubs.push_back(c);assert(r.cubs.size()==8);if(seen.insert(r.cubs).second)rg.push_back(r);}
 assert(rg.size()==30);stable_sort(rg.begin(),rg.end(),[](const Rg&a,const Rg&b){auto n=[](const Rg&r){int k=0;for(int c:r.cubs)k+=c>=12;return k;};return n(a)<n(b);}); // least overlap with the standard region first
 assert(rg.back().cubs[0]==12);
 auto view=[&](const St&g0,int v){auto&r=rg[v];St x;x.fill(255);for(int c:r.cubs)x[c]=g0[c];return within(conjS(x,r.s,r.J,r.K));};
 typedef array<u8,60> F; // full sticker maps
 auto full=[&](const St&a){F f;for(int i=0;i<60;i++)f[i]=rt(a[i/3],i%3);return f;};auto st=[&](const F&f){St a;for(int c=0;c<20;c++)a[c]=f[3*c];return a;};
 auto inv_=[&](const F&f){F o;for(int i=0;i<60;i++)o[f[i]]=i;return o;};
 // B: every stage B element of length 16, expanded under inverse and the 4 symmetries. File uses tfilter's corner labels.
 vector<int> fs;for(int f=0;f<12;f++){bool ok=true;for(int c:g.fc[f])ok&=c<12;if(ok)fs.push_back(f);}assert(fs.size()==4);
 int RR=-1;for(int f:fs){int k=0;for(int h:fs)k+=g.adj[f][h];if(k==2&&RR<0)RR=f;}int lab[20],un[20],o_=0;for(int c=12;c<20;c++)lab[c]=c;
 for(int ps=0;ps<2;ps++)for(int c=0;c<12;c++){bool in=false;for(int f:fs)if(f!=RR)in|=count(g.fc[f].begin(),g.fc[f].end(),c)>0;if(in==(ps==0))lab[c]=o_++;}for(int c=0;c<20;c++)un[lab[c]]=c;
 vector<F> gen;set<F> BS;{ifstream f(av[3]);string l;while(getline(f,l)){istringstream z(l);string a;z>>a;int fc=0,pw=0;if(a=="M")z>>fc>>pw;F x;for(int i=0;i<60;i++)x[i]=i;for(int i=0;i<36;i++){int v;z>>v;x[3*un[i/3]+i%3]=3*un[v/3]+v%3;}
   if(a=="M"){bool hit=false;for(auto&m:g.mv)if(m.face==fc&&m.pw==pw){hit=true;for(int i=0;i<60;i++)assert(m.p[i]==x[i]);}assert(hit);continue;}
   for(auto y:{x,inv_(x)})for(auto&s:sy){F c;for(int i=0;i<60;i++)c[s[i]]=s[y[i]];for(int i=36;i<60;i++)assert(c[i]==i);BS.insert(c);}}}
 vector<F> BB(BS.begin(),BS.end());printf("B elements %zu\n",BB.size());fflush(stdout);
 vector<array<u64,5>> LV;vector<F> W;string mode=av[4];mt19937_64 rn(ac>6?atoi(av[6]):1);auto word=[&](int n){F f;for(int i=0;i<60;i++)f[i]=i;int l=-1;while(n){auto&m=g.mv[rn()%48];if(m.face==l)continue;l=m.face;for(auto&x:f)x=m.p[x];n--;}return f;};
 if(mode=="test"){int N=atoi(av[5]);for(int n:{1,5,8,9,10,12,60}){int k=0,ki=0,all=0;for(int i=0;i<N;i++){F f=word(n);St a=st(f),b=st(inv_(f));bool z=true;for(int v=0;v<30;v++){bool p=view(a,v),q=view(b,v);z&=p&&q;}k+=view(a,29);ki+=view(b,0);all+=z;}printf("words of %d: standard view %d, an inverse view %d, all 60 views %d, of %d\n",n,k,ki,all,N);fflush(stdout);}return 0;}
 if(mode=="pilot"){size_t N=atol(av[5]);while(W.size()<N){F f=word(10);if(!view(st(f),29))W.push_back(f);}}
 else{FILE*f=fopen(av[4],"rb");assert(f);St a;u64 q[5];while(fread(a.data(),1,20,f)==20&&fread(q,8,5,f)==5){W.push_back(full(a));LV.push_back({q[0],q[1],q[2],q[3],q[4]});}fclose(f);}
 atomic<size_t> ix2{0};mutex mu2;vector<u64> hist(61,0);FILE*fo=fopen((string(av[4])+".left").c_str(),"wb");vector<thread> th;auto t0=chrono::steady_clock::now();
 for(int t=0;t<T;t++)th.emplace_back([&]{vector<u64> h(61,0);while(1){size_t i=ix2.fetch_add(16);if(i>=W.size())break;for(size_t j=i;j<min(W.size(),i+16);j++){auto&w=W[j];assert(!view(st(w),29));for(size_t bn=0;bn<BB.size();bn++){if(!LV.empty()&&!(LV[j][bn>>6]>>(bn&63)&1))continue;auto&b=BB[bn];F x;for(int s=0;s<60;s++)x[s]=w[b[s]];St a=st(x);int v=0;for(;v<29&&!view(a,v);v++);if(v==29){a=st(inv_(x));for(;v<59&&!view(a,v-29);v++);}h[v]++;
    if(v==59){lock_guard<mutex> l(mu2);St y=st(x);fwrite(y.data(),1,20,fo);}}}}lock_guard<mutex> l(mu2);for(int k=0;k<61;k++)hist[k]+=h[k];});for(auto&x:th)x.join();fclose(fo);
 printf("cosets %zu, pairs %zu, %.1f s\nviews tried before one was within 9:",W.size(),W.size()*BB.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());for(int k=0;k<60;k++)printf(" %lu",hist[k]);printf("\npairs with no view within 9: %lu\n",hist[59]);
}
