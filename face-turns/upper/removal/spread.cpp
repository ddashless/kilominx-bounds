// Spread a set of solved stage A cosets by more turns. usage: spread threads turns dir seeds|none ; dir/lev0 is changed in place
// Based on abfs.cpp: exact BFS of stage A: all positions of the 8 corners of two adjacent faces, whole-puzzle rotations removed.
// State: c0 (label 19) at home, 7 tracked cubies. Partition = locations of {18,a3,b3} modulo the 4 symmetries of the region;
// inside a partition, one bit per placement of the other four cubies (48*45*42 rows of 39 bits, 5 bytes each).
#include "../geo.h"
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
static const int ROWS=48*45*42;static const size_t PB=ROWS*5+8;
int main(int ac,char**av){int T=atoi(av[1]);int maxL=atoi(av[2]);string dir=av[3];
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
 vector<u64> pc(NP,0);auto open_=[&](int l){string f=dir+"/lev"+to_string(l&1);int fd=open(f.c_str(),O_RDWR|O_CREAT|O_TRUNC,0644);if(ftruncate(fd,NP*PB))abort();return fd;};
 const u64 M39=(1ull<<39)-1;auto get=[&](const u8*p,int r){u64 w;memcpy(&w,p+5*(size_t)r,8);return w&M39;};
 // cur = existing bitmap dir/lev0 (one bit per solved coset); seeds from av[4] (u64 keys: 18,a3,b3,t2 at 6 bits each, bit 63 = safe) are added in place, all 4 images
 auto slot=[&](int c){return c==19?7:slotT1(c)>=0?slotT1(c):3+slotT2(c);};int cub[8]={18,a3,b3,t2[0],t2[1],t2[2],t2[3],19};
 int cur=open((dir+"/lev0").c_str(),O_RDWR);assert(cur>=0);{u8*R=(u8*)mmap(0,NP*PB,PROT_READ|PROT_WRITE,MAP_SHARED,cur,0);assert(R!=MAP_FAILED);
  vector<array<int8_t,60>> PL(NP);for(size_t P=0;P<NP;P++){int L[60];loc(part[P],L);for(int i=0;i<60;i++)PL[P][i]=L[i];}
  if(string(av[4])!="none"){int sf=open(av[4],O_RDONLY);size_t n=lseek(sf,0,SEEK_END)/8;const u64*K=(const u64*)mmap(0,n*8,PROT_READ,MAP_SHARED,sf,0);printf("seeds %zu\n",n);
   // bucket bit addresses by partition range first, so that pages are touched in order
   const int BK=64;vector<vector<u64>> bk(BK);vector<mutex> bm(BK);auto flush=[&](int b,vector<u64>&v){lock_guard<mutex> l(bm[b]);bk[b].insert(bk[b].end(),v.begin(),v.end());v.clear();};
   const size_t CH=1<<27;for(size_t c0=0;c0<n;c0+=CH){size_t c1=min(n,c0+CH);vector<thread> th;for(int w=0;w<T;w++)th.emplace_back([&,w]{vector<vector<u64>> my(BK);for(size_t i=c0+w;i<c1;i+=T){u64 k=K[i];assert(k>>63);int L[8];for(int j=0;j<7;j++)L[j]=k>>(6*(6-j))&63;L[7]=57;u64 pr=~0ull;
       for(int q=0;q<4;q++){int o[8];int i0=si[q][19];auto&r=rot60[home[sy[q][rt(L[slot(i0)],dk[q][i0])]]];for(int j=0;j<8;j++)o[slot(dj[q][cub[j]])]=r[sy[q][rt(L[j],dk[q][cub[j]])]];assert(o[7]==57);
         int x=enc(o);size_t P=pid[x];auto&t=part[P];if(t[0]!=o[0]||t[1]!=o[1]||t[2]!=o[2])continue;auto&l=PL[P];int rr=rid[(l[o[3]]*48+l[o[4]])*48+l[o[5]]];int bit=__builtin_popcountll(val[rr]&((1ull<<l[o[6]])-1));u64 ad=(P*PB+5*(size_t)rr)*8+bit;if(ad==pr)continue;pr=ad;int b=P*BK/NP;my[b].push_back(ad);if(my[b].size()>4096)flush(b,my[b]);}
       assert(pr!=~0ull);}for(int b=0;b<BK;b++)flush(b,my[b]);});for(auto&x:th)x.join();
     atomic<int> ib{0};th.clear();for(int w=0;w<T;w++)th.emplace_back([&]{while(1){int b=ib++;if(b>=BK)break;for(u64 ad:bk[b])__atomic_fetch_or(&R[ad>>3],(u8)(1<<(ad&7)),__ATOMIC_RELAXED);bk[b].clear();}});for(auto&x:th)x.join();}}
  atomic<size_t> ix{0};vector<thread> th;for(int w=0;w<T;w++)th.emplace_back([&]{while(1){size_t P=ix++;if(P>=NP)break;u64 c=0;for(int r=0;r<ROWS;r++)c+=__builtin_popcountll(get(R+P*PB,r));pc[P]=c;}});for(auto&x:th)x.join();munmap(R,NP*PB);}
 const u64 TOT=(u64)19*3*54*51*(48ull*45*42*39);u64 prev=0;for(size_t P=0;P<NP;P++)prev+=pc[P]*orb[P];printf("total states %lu\nstart: %lu\n",TOT,prev);auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 for(int lev=1;lev<=maxL;lev++){const u8*R=(const u8*)mmap(0,NP*PB,PROT_READ,MAP_SHARED,cur,0);madvise((void*)R,NP*PB,MADV_NORMAL);int nx=open_(lev);vector<u64> nc(NP,0);atomic<size_t> ix{0};
  auto work=[&](){vector<u64> W(ROWS);vector<u8> out(PB);while(1){size_t P=ix++;if(P>=NP)break;auto t=part[P];const u8*own=R+P*PB;u64 left=(u64)ROWS*39-pc[P];
     if(!left){memcpy(out.data(),own,PB);if(pwrite(nx,out.data(),PB,P*PB)!=(ssize_t)PB)abort();nc[P]=pc[P];continue;}
     bool any=pc[P]>0;struct J{int m,s;size_t p;};vector<J> js;for(int m=0;m<48;m++){int q[3];for(int i=0;i<3;i++)q[i]=g.mv[m].p[t[i]];int x=enc(q);if(pc[pid[x]])js.push_back({m,canS[x],(size_t)pid[x]}),any=true;}
     if(!any)continue;stable_sort(js.begin(),js.end(),[](const J&a,const J&b){return (a.s!=0)<(b.s!=0);});
     if(pc[P])for(int r=0;r<ROWS;r++)W[r]=_pdep_u64(get(own,r),val[r]);else fill(W.begin(),W.end(),0);
     int L[60],inv[48];loc(t,L);for(int s=0;s<60;s++)if(L[s]>=0)inv[L[s]]=s;
     for(auto&j:js){if(!left)break;const u8*S=R+j.p*PB;int L2[60];loc(part[j.p],L2);int q[3];for(int i=0;i<3;i++)q[i]=g.mv[j.m].p[t[i]];int rr=canR[enc(q)];
       int f[4][48],fi[4][48],pm[4];for(int i=0;i<4;i++){int c=t2[i];pm[i]=slotT2(dj[j.s][c]);for(int x=0;x<48;x++){int y=L2[rot60[rr][sy[j.s][rt(g.mv[j.m].p[inv[x]],dk[j.s][c])]]];assert(y>=0);f[i][x]=y;fi[i][y]=x;}}
       if(j.s==0){alignas(64) u8 b[64];for(int x=0;x<64;x++)b[x]=x<48?f[3][x]:63;__m512i Bs=_mm512_load_si512(b);left=0;
         for(int r=0;r<ROWS;r++){u64 w=W[r];if(w!=val[r]){int r2=rid[(f[0][row[r][0]]*48+f[1][row[r][1]])*48+f[2][row[r][2]]];u64 s=get(S,r2);if(s){s=_pdep_u64(s,val[r2]);w|=_cvtmask64_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(s),Bs));W[r]=w;}left+=39-__builtin_popcountll(w);}}
       }else if(pc[j.p]<left){ // push source elements
         for(int r=0;r<ROWS;r++){u64 s=get(S,r);if(!s)continue;s=_pdep_u64(s,val[r]);int y[4]={row[r][0],row[r][1],row[r][2],0};while(s){y[3]=__builtin_ctzll(s);s&=s-1;int x0=fi[0][y[pm[0]]],x1=fi[1][y[pm[1]]],x2=fi[2][y[pm[2]]],x3=fi[3][y[pm[3]]];u64&w=W[rid[(x0*48+x1)*48+x2]];u64 b=1ull<<x3;left-=!(w&b);w|=b;}}
       }else for(int r=0;r<ROWS;r++){u64 u=val[r]&~W[r];if(!u)continue;int y[4];for(int i=0;i<3;i++)y[pm[i]]=f[i][row[r][i]];while(u){int x=__builtin_ctzll(u);u&=u-1;y[pm[3]]=f[3][x];int r2=rid[(y[0]*48+y[1])*48+y[2]];int bit=__builtin_popcountll(val[r2]&((1ull<<y[3])-1));if(S[5*(size_t)r2+(bit>>3)]>>(bit&7)&1){W[r]|=1ull<<x;left--;}}}
     }
     memset(out.data(),0,PB);u64 c=0;for(int r=0;r<ROWS;r++){u64 w=_pext_u64(W[r],val[r]);c+=__builtin_popcountll(w);memcpy(&out[5*(size_t)r],&w,5);}nc[P]=c;if(c&&pwrite(nx,out.data(),PB,P*PB)!=(ssize_t)PB)abort();
   }};
  vector<thread> th;for(int i=0;i<T;i++)th.emplace_back(work);for(auto&x:th)x.join();
  munmap((void*)R,NP*PB);close(cur);cur=nx;pc=nc;u64 sum=0;for(size_t P=0;P<NP;P++)sum+=pc[P]*orb[P];printf("%d: %lu  (left %lu) t=%.0f\n",lev,sum-prev,TOT-sum,now()-t0);fflush(stdout);
  if(sum==TOT){puts("COMPLETE");break;}prev=sum;}
}
