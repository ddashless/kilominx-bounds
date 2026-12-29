// Which positions need >10 moves in stage A for EVERY choice of the two adjacent faces?
// Uses the level-10 bitmap of abfs. Setup copied from abfs.cpp.
// Exact BFS of stage A: all positions of the 8 corners of two adjacent faces, whole-puzzle rotations removed.
// State: c0 (label 19) at home, 7 tracked cubies. Partition = locations of {18,a3,b3} modulo the 4 symmetries of the region;
// inside a partition, one bit per placement of the other four cubies (48*45*42 rows of 39 bits, 5 bytes each).
#include "../../face-turns/upper/geo.h"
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

 const u64 M39=(1ull<<39)-1;
 // 1. every position at distance 11 in stage A, all 4 images, as locations of the 7 cubies in fixed order
 int cub[7]={18,a3,b3,t2[0],t2[1],t2[2],t2[3]};typedef array<u8,20> St; // St[c]=sticker location of cubie c's reference sticker, 255 unknown
 auto key=[&](const St&s){u64 k=0;for(int i=0;i<7;i++)k=k<<6|s[cub[i]];return k;};
 auto conjS=[&](const St&g0,const array<int,60>&s,const int*J,const int*K){ // sigma g sigma^-1, then rotate c0 home (if cubie mapped to c0 is known)
   St o;o.fill(255);for(int c=0;c<20;c++)if(g0[c]!=255)o[J[c]]=s[rt(g0[c],K[c])];assert(o[19]!=255);auto&r=rot60[home[o[19]]];for(auto&x:o)if(x!=255)x=r[x];return o;};
 int fd=open(f10.c_str(),O_RDONLY);const u8*R=(const u8*)mmap(0,NP*PB,PROT_READ,MAP_SHARED,fd,0);madvise((void*)R,NP*PB,MADV_SEQUENTIAL);
 vector<St> D;mutex mu;atomic<size_t> ix{0};u64 raw=0,wsum=0;{vector<thread> th;for(int w=0;w<T;w++)th.emplace_back([&]{vector<St> my;u64 wr=0;while(1){size_t P=ix++;if(P>=NP)break;auto t=part[P];int L[60],inv[48];loc(t,L);for(int s=0;s<60;s++)if(L[s]>=0)inv[L[s]]=s;const u8*S=R+P*PB;
    for(int r=0;r<ROWS;r++){u64 v;memcpy(&v,S+5*(size_t)r,8);v&=M39;if(v==M39)continue;u64 u=val[r]&~_pdep_u64(v,val[r]);while(u){int e=__builtin_ctzll(u);u&=u-1;wr+=orb[P];St s;s.fill(255);s[19]=57;for(int i=0;i<3;i++)s[t1c[i]]=t[i];for(int i=0;i<3;i++)s[t2[i]]=inv[row[r][i]];s[t2[3]]=inv[e];for(int q=0;q<4;q++)my.push_back(conjS(s,sy[q],dj[q],dk[q]));}}}
    lock_guard<mutex> l(mu);D.insert(D.end(),my.begin(),my.end());wsum+=wr;});for(auto&x:th)x.join();}
 sort(D.begin(),D.end(),[&](const St&a,const St&b){return key(a)<key(b);});D.erase(unique(D.begin(),D.end()),D.end());printf("positions beyond the bitmap: %zu (weighted %lu)\n",D.size(),wsum);fflush(stdout);
 // hash set of keys
 size_t HM=1;while(HM<D.size()*2)HM*=2;HM--;vector<u64> H(HM+1,~0ull);auto hs=[&](u64 k){k*=0x9E3779B97F4A7C15ull;k^=k>>32;return k&HM;};for(auto&s:D){u64 k=key(s);size_t h=hs(k);while(H[h]!=~0ull)h=(h+1)&HM;H[h]=k;}
 auto in=[&](u64 k){size_t h=hs(k);while(H[h]!=~0ull){if(H[h]==k)return true;h=(h+1)&HM;}return false;};
 // 2. the 30 two-face regions: symmetry tau taking region i to the standard one
 struct Rg{array<int,60> s;int J[20],K[20];vector<int> cubs;};vector<Rg> rg;set<vector<int>> seen;
 for(auto&s:rot60){Rg r;r.s=s;for(int i=0;i<20;i++)for(int k=0;k<3;k++)if(s[3*i+k]%3==0){r.J[i]=s[3*i+k]/3;r.K[i]=k;}for(int c=0;c<20;c++)if(r.J[c]>=12)r.cubs.push_back(c);assert(r.cubs.size()==8);if(seen.insert(r.cubs).second)rg.push_back(r);}
 assert(rg.size()==30);vector<int> std8;for(int c=12;c<20;c++)std8.push_back(c);
 auto bad=[&](const St&s,const Rg&r){St x;x.fill(255);for(int c:r.cubs)x[c]=s[c];St o=conjS(x,r.s,r.J,r.K);return in(key(o));};
 for(size_t i=0;i<D.size();i+=1+D.size()/1000000)if(auto&s=D[i];!bad(s,*find_if(rg.begin(),rg.end(),[&](const Rg&r){return r.cubs==std8;}))){puts("SELF TEST FAILED");return 1;}
 // 3. extend: keep only positions that are at 11 for every region tested so far
 vector<bool> known(20,false),used(30,false);for(int c:std8)known[c]=true;for(int i=0;i<30;i++)if(rg[i].cubs==std8)used[i]=true;vector<St> cur=D;
 for(int step=1;step<30&&cur.size();step++){int b=-1,bn=99;for(int i=0;i<30;i++)if(!used[i]){int n=0;for(int c:rg[i].cubs)n+=!known[c];if(n<bn)bn=n,b=i;}
   used[b]=true;vector<int> nw;for(int c:rg[b].cubs)if(!known[c])nw.push_back(c),known[c]=true;
   vector<St> nx;ix=0;vector<thread> th;for(int w=0;w<T;w++)th.emplace_back([&]{vector<St> my;while(1){size_t i=ix.fetch_add(64);if(i>=cur.size())break;for(size_t j=i;j<min(cur.size(),i+64);j++){St s=cur[j];
        auto rec=[&](auto&&self,size_t d)->void{if(d==nw.size()){if(bad(s,rg[b]))my.push_back(s);return;}u32 occ=0;for(int c=0;c<20;c++)if(s[c]!=255)occ|=1u<<(s[c]/3);for(int l=0;l<60;l++)if(!(occ>>(l/3)&1)){s[nw[d]]=l;self(self,d+1);}s[nw[d]]=255;};rec(rec,0);}}
      lock_guard<mutex> l(mu);nx.insert(nx.end(),my.begin(),my.end());});for(auto&x:th)x.join();cur.swap(nx);
   printf("regions tested %d, new corners %zu, positions still beyond it everywhere: %zu\n",step+1,nw.size(),cur.size());fflush(stdout);}
 FILE*o=fopen(av[3],"wb");for(auto&s:cur)fwrite(s.data(),1,20,o);fclose(o);puts("DONE");
}
