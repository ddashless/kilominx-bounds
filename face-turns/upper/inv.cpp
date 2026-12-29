// Stage B: group K of the 4 faces missing Q, acting on 12 corners. |K| = 962280*44089920.
// H=<U,L> on 8 corners. 64 cosets at once, one bit each: closure under H is the same for every coset.
// usage: b3 n p batches threads outfile  (words to length p, H-closure after that; leftovers >n: t1 index, h index)
#include "geo.h"
#include <sys/mman.h>
int main(int ac,char**av){
 Geo g;vector<int> fs;for(int f=0;f<12;f++){bool ok=true;for(int c:g.fc[f])ok&=c<12;if(ok)fs.push_back(f);}
 int U=-1,L=-1;for(int f:fs){int k=0;for(int h:fs)k+=g.adj[f][h];if(k==3){if(U<0)U=f;else L=f;}}assert(fs.size()==4&&L>=0);
 int lab[20],o=0;for(int c=12;c<20;c++)lab[c]=c;for(int pass=0;pass<2;pass++)for(int c=0;c<12;c++){bool in=count(g.fc[U].begin(),g.fc[U].end(),c)||count(g.fc[L].begin(),g.fc[L].end(),c);if(in==(pass==0))lab[c]=o++;}
 vector<Move> mv;vector<int> isH;
 for(auto&m:g.mv)if(count(fs.begin(),fs.end(),m.face)){Move q=m;for(int s=0;s<60;s++)q.p[3*lab[s/3]+s%3]=3*lab[m.p[s]/3]+m.p[s]%3;mv.push_back(q);isH.push_back(m.face==U||m.face==L);}
 Geo gg=g;gg.mv=mv;vector<int> all;for(int i=0;i<16;i++)all.push_back(i);vector<u64> c1;auto d1=bfs(gg,{8,9,10,11},all,c1,36);
 // symmetries preserving the 4 faces
 vector<array<int,60>> sy;for(int c=0;c<20;c++){int pr[6][3]={{0,1,2},{1,2,0},{2,0,1},{1,0,2},{0,2,1},{2,1,0}};for(auto&q:pr){
   V3 a=g.F[g.cf[0][0]],b=g.F[g.cf[0][1]],d=g.F[g.cf[0][2]];V3 A=g.F[g.cf[c][q[0]]],B=g.F[g.cf[c][q[1]]],D=g.F[g.cf[c][q[2]]];double det=dot(a,cross(b,d));V3 bd=cross(b,d),da=cross(d,a),ab=cross(a,b);
   auto M=[&](V3 v){double x=dot(v,bd)/det,y=dot(v,da)/det,z=dot(v,ab)/det;V3 r;for(int i=0;i<3;i++)r[i]=x*A[i]+y*B[i]+z*D[i];return r;};
   bool ok=true;for(int f:fs)ok&=(bool)count(fs.begin(),fs.end(),g.findF(M(g.F[f])));if(!ok)continue;
   array<int,60> s;for(int e=0;e<60;e++){int c2=g.findC(M(g.C[e/3])),f2=g.findF(M(g.F[g.cf[e/3][e%3]]));int k=g.sid(c2,f2);s[3*lab[e/3]+e%3]=3*lab[k/3]+k%3;}sy.push_back(s);}}
 assert(sy.size()==4);
 auto conj=[&](u32 x,const array<int,60>&s){int t[4],q[4];for(int k=3;k>=0;k--){t[k]=x%36;x/=36;}
   for(int k=0;k<4;k++)for(int j=0;j<3;j++){int img=s[3*(8+k)+j];if(img%3==0){int l=t[k]/3*3+(t[k]%3+j)%3;q[img/3-8]=s[l];}}
   u32 z=0;for(int k=0;k<4;k++)z=z*36+q[k];return z;};
 vector<u32> t1s;size_t tot=0,wt=0;for(u32 i=0;i<d1.size();i++)if(d1[i]!=255){tot++;bool mn=true;set<u32> orb;for(auto&s:sy){u32 z=conj(i,s);assert(d1[z]==d1[i]);orb.insert(z);mn&=z>=i;}if(mn)t1s.push_back(i),wt+=orb.size();}
 assert(wt==tot&&tot==962280);fprintf(stderr,"cosets %zu reduced %zu\n",tot,t1s.size());
 vector<int> Hm;for(int i=0;i<16;i++)if(isH[i])Hm.push_back(i);
 vector<uint16_t> rk(1<<24,65535);vector<array<u8,8>> perms;{array<u8,8> a;iota(a.begin(),a.end(),0);do{int s=0;for(int i=0;i<8;i++)for(int j=0;j<i;j++)s^=a[j]>a[i];if(!s){u32 k=0;for(int i=0;i<8;i++)k|=a[i]<<3*i;rk[k]=perms.size();perms.push_back(a);}}while(next_permutation(a.begin(),a.end()));}
 int NP=perms.size();int p3[8]={1,3,9,27,81,243,729,0};static uint16_t PM[8][20160],OM[8][2187];
 for(int j=0;j<8;j++){const u8*q=mv[Hm[j]].p;for(int i=0;i<NP;i++){u32 k=0;for(int c=0;c<8;c++)k|=(q[3*perms[i][c]]/3)<<3*c;PM[j][i]=rk[k];assert(rk[k]!=65535);}
  for(int x=0;x<2187;x++){int t[8],y=x,s=0;for(int i=0;i<7;i++){t[i]=y%3;y/=3;s+=t[i];}t[7]=(30-s)%3;int z=0;for(int i=0;i<8;i++){int l=q[3*i+t[i]];z+=(l%3)*p3[l/3];}OM[j][x]=z;}}

 // A position and its inverse need the same number of moves. Keep only entries whose inverse is also unresolved.
 // usage: inv in.ge out threads
 int T=atoi(av[3]);typedef array<u8,36> E;
 vector<int> ci(d1.size(),-1);for(size_t i=0;i<t1s.size();i++)ci[t1s[i]]=i;vector<E> st(t1s.size());
 for(size_t i=0;i<t1s.size();i++){int t[4];u32 y=t1s[i];for(int z=3;z>=0;z--){t[z]=y%36;y/=36;}E w;for(int s=0;s<36;s++)w[s]=s;int d=d1[t1s[i]];
  while(d)for(int m=0;m<16;m++){int q[4];u32 z=0;for(int j=0;j<4;j++)z=z*36+(q[j]=mv[m].p[t[j]]);if(d1[z]==d-1){memcpy(t,q,16);for(auto&v:w)v=mv[m].p[v];d--;break;}}for(int s=0;s<36;s++)st[i][w[s]]=s;}
 auto elem=[&](u32 t1,u32 h){const E&S=st[ci[t1]];E W;int o=h%2187,sm=0,tw[8];for(int i=0;i<7;i++){tw[i]=o%3;o/=3;sm+=tw[i];}tw[7]=(30-sm)%3;auto&P=perms[h/2187];
  for(int c=0;c<12;c++)for(int j=0;j<3;j++){int pos=c<8?P[c]:c;W[S[3*c+j]]=3*pos+(j+(c<8?tw[pos]:0))%3;}return W;}; // W: word that marks the entry; the position is its inverse
 auto entry=[&](const E&W,u32&t1,u32&h){ // W -> canonical entry, smallest coset over the 4 symmetries, all ties returned as min h
  u32 best=~0u,bh=~0u;for(auto&s:sy){E V;for(int i=0;i<36;i++)V[s[i]]=s[W[i]];E x;for(int i=0;i<36;i++)x[V[i]]=i;u32 t=0;for(int c=8;c<12;c++)t=t*36+x[3*c];if(t>best||ci[t]<0)continue;
   const E&S=st[ci[t]];u32 key=0;int o=0,sm=0;for(int c=0;c<12;c++){int l=V[S[3*c]];if(c>=8){if(l!=3*c)abort();continue;}key|=(l/3)<<3*c;o+=(l%3)*p3[l/3];sm+=l%3;}if(sm%3||rk[key]==65535)abort();u32 hh=(u32)rk[key]*2187+o;
   if(t<best||hh<bh)best=t,bh=hh;}
  if(best==~0u)abort();t1=best;h=bh;};
 FILE*f=fopen(av[1],"rb");fseek(f,0,2);size_t N=ftell(f)/8;rewind(f);vector<array<u32,2>> e(N);assert(fread(e.data(),8,N,f)==N);
 {mt19937_64 r(3);for(int q=0;q<200000;q++){auto x=e[r()%N];E W=elem(x[0],x[1]);u32 a,b,c,d;entry(W,a,b);E V=elem(a,b);entry(V,c,d);assert(c==a&&d==b);bool same=false;for(auto&s:sy){E Y;for(int i=0;i<36;i++)Y[s[i]]=s[W[i]];same|=Y==V;}assert(same);}puts("self test ok");}
 // every entry stored canonically in a hash set
 size_t M=1;while(M<N*2)M*=2;vector<atomic<u64>> H(M);auto hs=[&](u64 k){k*=0x9E3779B97F4A7C15ull;k^=k>>32;k*=0xD6E8FEB86659FD93ull;return (k^(k>>32))&(M-1);};
 auto par=[&](auto fn){vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{fn(t,N*t/T,N*(t+1)/T);});for(auto&x:th)x.join();};
 atomic<size_t> uniq{0};par([&](int,size_t a,size_t b){size_t u=0;for(size_t i=a;i<b;i++){u32 t,h;entry(elem(e[i][0],e[i][1]),t,h);u64 k=((u64)t<<32|h)+1;for(size_t z=hs(k);;z=(z+1)&(M-1)){u64 v=H[z];if(!v){if(H[z].compare_exchange_strong(v,k)){u++;break;}}if(v==k)break;}}uniq+=u;});
 vector<vector<array<u32,2>>> out(T);
 par([&](int t,size_t a,size_t b){for(size_t i=a;i<b;i++){E W=elem(e[i][0],e[i][1]),x;for(int j=0;j<36;j++)x[W[j]]=j;u32 q,h;entry(x,q,h);u64 k=((u64)q<<32|h)+1;for(size_t z=hs(k);;z=(z+1)&(M-1)){u64 v=H[z];if(!v)break;if(v==k){out[t].push_back(e[i]);break;}}}});
 size_t left=0;FILE*g2=fopen(av[2],"wb");for(auto&v:out){fwrite(v.data(),8,v.size(),g2);left+=v.size();}fclose(g2);printf("entries %zu distinct %zu left after inverse %zu\n",N,uniq.load(),left);}
