// Filter for c3.cpp leftovers. usage: tfilter outprefix file... ; reads level-15 records
// A position is open only if it, its inverse and their images under all 4 symmetries of the four faces are listed.
// Writes outprefix.txt: the 16 moves and one element per open class, in the format conv.py reads.
#include "../geo.h"
#include <sys/mman.h>
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int ac,char**av){bool FTM=true;assert(ac>=3);
 Geo g;vector<int> fs;for(int f=0;f<12;f++){bool ok=true;for(int c:g.fc[f])ok&=c<12;if(ok)fs.push_back(f);}assert(fs.size()==4);
 int R=-1;for(int f:fs){int k=0;for(int h:fs)k+=g.adj[f][h];if(k==2&&R<0)R=f;}assert(R>=0);
 auto inH=[&](int f){return f!=R;};int lab[20],o=0;for(int c=12;c<20;c++)lab[c]=c;for(int ps=0;ps<2;ps++)for(int c=0;c<12;c++){bool in=false;for(int f:fs)if(inH(f))in|=count(g.fc[f].begin(),g.fc[f].end(),c)>0;if(in==(ps==0))lab[c]=o++;if(ps==0&&c==11)assert(o==10);}
 vector<Move> mv;vector<int> isH,wt,g1;for(auto&m:g.mv)if(count(fs.begin(),fs.end(),m.face)){Move q=m;for(int s=0;s<60;s++)q.p[3*lab[s/3]+s%3]=3*lab[m.p[s]/3]+m.p[s]%3;int w=FTM||m.pw==1||m.pw==4?1:2;if(w==1)g1.push_back(mv.size());mv.push_back(q);isH.push_back(inH(m.face));wt.push_back(w);}
 Geo gg=g;gg.mv=mv;vector<u64> c1;auto d1=bfs(gg,{10,11},g1,c1,36);
 vector<array<int,60>> sy;for(int c=0;c<20;c++){int pr[6][3]={{0,1,2},{1,2,0},{2,0,1},{1,0,2},{0,2,1},{2,1,0}};for(auto&q:pr){
   V3 a=g.F[g.cf[0][0]],b=g.F[g.cf[0][1]],d=g.F[g.cf[0][2]];V3 A=g.F[g.cf[c][q[0]]],B=g.F[g.cf[c][q[1]]],D=g.F[g.cf[c][q[2]]];double det=dot(a,cross(b,d));V3 bd=cross(b,d),da=cross(d,a),ab=cross(a,b);
   auto M=[&](V3 v){double x=dot(v,bd)/det,y=dot(v,da)/det,z=dot(v,ab)/det;V3 r;for(int i=0;i<3;i++)r[i]=x*A[i]+y*B[i]+z*D[i];return r;};
   bool ok=true;for(int f:fs)ok&=(bool)count(fs.begin(),fs.end(),g.findF(M(g.F[f])));ok=ok&&g.findF(M(g.F[R]))==R;if(!ok)continue;
   array<int,60> s;for(int e=0;e<60;e++){int k=g.sid(g.findC(M(g.C[e/3])),g.findF(M(g.F[g.cf[e/3][e%3]])));s[3*lab[e/3]+e%3]=3*lab[k/3]+k%3;}sy.push_back(s);}}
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

 typedef array<u8,36> E;auto comp=[](const array<int,60>&s,const E&W){E V;for(int i=0;i<36;i++)V[s[i]]=s[W[i]];return V;};
 // all 4 symmetries of the four faces, not only the 2 that keep R
 vector<array<int,60>> s4;for(int c=0;c<20;c++){int pr[6][3]={{0,1,2},{1,2,0},{2,0,1},{1,0,2},{0,2,1},{2,1,0}};for(auto&q:pr){
   V3 a=g.F[g.cf[0][0]],b=g.F[g.cf[0][1]],d=g.F[g.cf[0][2]];V3 A=g.F[g.cf[c][q[0]]],B=g.F[g.cf[c][q[1]]],D=g.F[g.cf[c][q[2]]];double det=dot(a,cross(b,d));V3 bd=cross(b,d),da=cross(d,a),ab=cross(a,b);
   auto M=[&](V3 v){double x=dot(v,bd)/det,y=dot(v,da)/det,z=dot(v,ab)/det;V3 r;for(int i=0;i<3;i++)r[i]=x*A[i]+y*B[i]+z*D[i];return r;};
   bool ok=true;for(int f:fs)ok&=(bool)count(fs.begin(),fs.end(),g.findF(M(g.F[f])));if(!ok)continue;
   array<int,60> s;for(int e=0;e<60;e++){int k=g.sid(g.findC(M(g.C[e/3])),g.findF(M(g.F[g.cf[e/3][e%3]])));s[3*lab[e/3]+e%3]=3*lab[k/3]+k%3;}s4.push_back(s);}}
 assert(s4.size()==4);
 map<u32,E> si;for(u32 X:cs){int t[2]={(int)X/36,(int)X%36};vector<int> w;int d=d1[X];while(d)for(int m:g1){int a=mv[m].p[t[0]],b=mv[m].p[t[1]];if(d1[a*36+b]==d-1){t[0]=a;t[1]=b;w.push_back(m);d--;break;}}E z;for(int s=0;s<36;s++){u8 v=s;for(int m:w)v=mv[m].p[v];z[s]=v;}si[X]=z;} // z maps st image back: st[z[s]]=s
 auto hash=[&](const E&W){u64 x=0,y=0;for(int c=0;c<8;c++)x=x<<8|W[3*c];for(int c=8;c<12;c++)y=y<<8|W[3*c];x=(x*0x9E3779B97F4A7C15ull)^((y+1)*0xC2B2AE3D27D4EB4Full);x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;x*=0x94D049BB133111EBull;return x^x>>29;};
 auto two=[&](const E&W){u64 h=~0ull;for(auto&s:sy)h=min(h,hash(comp(s,W)));return h;}; // same for both images under the 2 symmetries c3 already used
 vector<E> el;vector<u64> hs;for(int i=2;i<ac;i++){FILE*f=fopen(av[i],"rb");assert(f);u32 e[4];while(fread(e,4,4,f)==4){if(e[3]!=15)continue;auto&P=pm[e[1]];int o=e[2],sm=0;
   // record: twist = t0 + 27*(t1 + 27*t2) is stored as 27*w+z with w = t1+27*t2, z = t0
   int tw[12]={};for(int c=0;c<9;c++){tw[c]=o%3;o/=3;sm+=tw[c];}assert(o==0);tw[9]=(30-sm)%3;const E&z=si.at(e[0]);E W;
   for(int s=0;s<36;s++){int v=s;/*sticker*/ int stv=-1;for(int q=0;q<36;q++)if(z[q]==v){stv=q;break;}int c=s/3,j=s%3,pos=c<10?P[c]:c;W[stv]=3*pos+(j+tw[c])%3;}
   el.push_back(W);hs.push_back(two(W));}fclose(f);}
 auto S=hs;sort(S.begin(),S.end());S.erase(unique(S.begin(),S.end()),S.end());
 auto has=[&](u64 h){return binary_search(S.begin(),S.end(),h);};
 set<u64> done;size_t open=0;FILE*fo=fopen((string(av[1])+".txt").c_str(),"w");for(auto&m:mv){fprintf(fo,"M %d %d",m.face,m.pw);for(int i=0;i<36;i++)fprintf(fo," %d",m.p[i]);fputs("\n",fo);}
 bool all=getenv("ALL");for(size_t i=0;i<el.size();i++){E x;for(int j=0;j<36;j++)x[el[i][j]]=j;bool k=true;u64 cl=~0ull;for(auto&s:s4)for(auto*w:{&el[i],&x}){u64 h=two(comp(s,*w));cl=min(cl,h);k&=has(h);}
  if(!k&&!all)continue;open++;if(!done.insert(cl).second)continue;fprintf(fo,"E");for(int j=0;j<36;j++)fprintf(fo," %d",el[i][j]);fputs("\n",fo);}
 fclose(fo);printf("records %zu distinct %zu open %zu classes written %zu\n",el.size(),S.size(),open,done.size());}
