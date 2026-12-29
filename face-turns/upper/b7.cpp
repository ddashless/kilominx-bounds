// Stage B: group K of the 4 faces missing Q, acting on 12 corners. |K| = 962280*44089920.
// H=<U,L> on 8 corners. 64 cosets at once, one bit each: closure under H is the same for every coset.
// usage: b3 n p batches threads outfile  (words to length p, H-closure after that; leftovers >n: t1 index, h index)
#include "geo.h"
#include <sys/mman.h>
int main(int ac,char**av){int n=atoi(av[1]),p=atoi(av[2]);long S=atol(av[3]);int T=atoi(av[4]);FILE*fo=fopen(av[5],"ab");string lg=string(av[5])+".log";set<size_t> have;{ifstream f(lg);size_t a;u64 x,y,z;while(f>>a>>x>>y>>z)have.insert(a);}FILE*fl=fopen(lg.c_str(),"a");FILE*f16=fopen((string(av[5])+".ge").c_str(),"ab");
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
 assert(wt==tot&&tot==962280);printf("cosets %zu reduced %zu\n",tot,t1s.size());
 vector<int> Hm;for(int i=0;i<16;i++)if(isH[i])Hm.push_back(i);
 vector<uint16_t> rk(1<<24,65535);vector<array<u8,8>> perms;{array<u8,8> a;iota(a.begin(),a.end(),0);do{int s=0;for(int i=0;i<8;i++)for(int j=0;j<i;j++)s^=a[j]>a[i];if(!s){u32 k=0;for(int i=0;i<8;i++)k|=a[i]<<3*i;rk[k]=perms.size();perms.push_back(a);}}while(next_permutation(a.begin(),a.end()));}
 int NP=perms.size();int p3[8]={1,3,9,27,81,243,729,0};static uint16_t PM[8][20160],OM[8][2187];
 for(int j=0;j<8;j++){const u8*q=mv[Hm[j]].p;for(int i=0;i<NP;i++){u32 k=0;for(int c=0;c<8;c++)k|=(q[3*perms[i][c]]/3)<<3*c;PM[j][i]=rk[k];assert(rk[k]!=65535);}
  for(int x=0;x<2187;x++){int t[8],y=x,s=0;for(int i=0;i<7;i++){t[i]=y%3;y/=3;s+=t[i];}t[7]=(30-s)%3;int z=0;for(int i=0;i<8;i++){int l=q[3*i+t[i]];z+=(l%3)*p3[l/3];}OM[j][x]=z;}}
 alignas(64) u8 tp[64]={},lo[64]={},hi[64]={};for(int s=0;s<24;s++){tp[s]=s/3;int w=(s%3)*p3[s/3];lo[s]=w&255;hi[s]=w>>8;}
 __m512i Tp=_mm512_load_si512(tp),Lo=_mm512_load_si512(lo),Hi=_mm512_load_si512(hi);vector<__m512i> MV;for(auto&m:mv)MV.push_back(_mm512_load_si512(m.p));
 vector<vector<int>> nxt(17);for(int m=0;m<16;m++)nxt[16].push_back(m);for(int a=0;a<16;a++)for(int b=0;b<16;b++){if(mv[a].face==mv[b].face)continue;if(gg.commute(a,b)&&mv[b].face<mv[a].face)continue;nxt[a].push_back(b);}
 // suffix lists: composite permutations of all canonical words of length SL, grouped by the coset they solve
 const int SL=5,NC=9; // NC: no closure up to this length, H-ending words are enumerated instead
 struct Suf{alignas(64) u8 p[64];};vector<Suf> sl[2];vector<u32> so[2];vector<u8> sf[2];
 for(int z=0;z<2;z++){vector<tuple<u32,u8,Suf>> tmp;vector<int> w;auto rec=[&](auto&&self,int last)->void{if((int)w.size()==SL){if(z==0&&isH[w.back()])return;Suf q;for(int i=0;i<64;i++){u8 v=i;if(i<60)for(int m:w)v=mv[m].p[v];q.p[i]=v;}
     int iv[60];for(int i=0;i<60;i++)iv[q.p[i]]=i;u32 t=0;for(int c=8;c<12;c++)t=t*36+iv[3*c];tmp.push_back({t,(u8)w[0],q});return;}for(int m:nxt[last]){w.push_back(m);self(self,m);w.pop_back();}};rec(rec,16);
   sort(tmp.begin(),tmp.end(),[](auto&a,auto&b){return get<0>(a)<get<0>(b);});so[z].assign(36*36*36*36+1,0);for(auto&t:tmp){so[z][get<0>(t)+1]++;sf[z].push_back(get<1>(t));sl[z].push_back(get<2>(t));}for(size_t i=1;i<so[z].size();i++)so[z][i]+=so[z][i-1];}
 u32 okm[17]={};for(int a=0;a<17;a++)for(int b:nxt[a])okm[a]|=1u<<b;
 if(ac>6){set<u32> q;FILE*f=fopen(av[6],"rb");u32 e[2];while(fread(e,4,2,f)==2)q.insert(e[0]);t1s.assign(q.begin(),q.end());}else{mt19937_64 r(7);shuffle(t1s.begin(),t1s.end(),r);}size_t nb=(t1s.size()+63)/64;if(S&&(size_t)S<nb)nb=S;
 atomic<size_t> ix{0};mutex mu;map<int,u64> unc;size_t done=0,cos=0;auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now(),tw=0,tc=0;
 size_t SZ=(size_t)NP*2187;auto alloc=[&]{void*q=mmap(0,SZ*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(q,SZ*8,MADV_HUGEPAGE);return (u64*)q;};
 auto work=[&](){u64*B=alloc(),*N=alloc();double a=0,b=0;
  while(1){size_t bi=ix++;if(bi>=nb)break;if(have.count(bi))continue;vector<pair<u32,u32>> g16;size_t b0=bi*64,cnt=min<size_t>(64,t1s.size()-b0);u64 full=cnt==64?~0ull:(1ull<<cnt)-1;memset(B,0,SZ*8);
   vector<array<u8,64>> st(cnt);for(size_t c=0;c<cnt;c++){u32 X=t1s[b0+c];int t[4];u32 y=X;for(int k=3;k>=0;k--){t[k]=y%36;y/=36;}vector<int> w;int d=d1[X];
     while(d)for(int m=0;m<16;m++){int q[4];u32 z=0;for(int k=0;k<4;k++)z=z*36+(q[k]=mv[m].p[t[k]]);if(d1[z]==d-1){memcpy(t,q,16);w.push_back(m);d--;break;}}
     u8 wp[36];for(int s=0;s<36;s++){u8 v=s;for(int m:w)v=mv[m].p[v];wp[v]=s;}st[c].fill(0);for(int k=0;k<12;k++)st[c][k]=wp[3*k];}
   u64 bit=0;u32 rb[64];fill(rb,rb+64,~0u);int rp=0;auto put=[&](__m512i q){__m128i pp=_mm512_castsi512_si128(_mm512_permutexvar_epi8(q,Tp));u32 key=_pext_u64(_mm_cvtsi128_si64(pp),0x0707070707070707ull);
     __m128i l=_mm_move_epi64(_mm512_castsi512_si128(_mm512_permutexvar_epi8(q,Lo))),h=_mm_move_epi64(_mm512_castsi512_si128(_mm512_permutexvar_epi8(q,Hi)));
     int e=_mm_cvtsi128_si32(_mm_sad_epu8(l,_mm_setzero_si128()))+256*_mm_cvtsi128_si32(_mm_sad_epu8(h,_mm_setzero_si128()));size_t ad=(size_t)rk[key]*2187+e;__builtin_prefetch(&B[ad],1);u32 o=rb[rp];rb[rp]=ad;rp=(rp+1)&63;if(o!=~0u)B[o]|=bit;};auto flush=[&]{for(u32&o:rb){if(o!=~0u)B[o]|=bit;o=~0u;}};
   int zz=0;auto key4=[](__m512i q){u32 a=_mm_extract_epi32(_mm512_castsi512_si128(q),2);return (((a&255)*36+(a>>8&255))*36+(a>>16&255))*36+(a>>24);};
   auto dfs=[&](auto&&self,__m512i v,int rem,int last)->void{
     if(rem==SL){u32 z=key4(v);for(u32 i=so[zz][z];i<so[zz][z+1];i++)if(okm[last]>>sf[zz][i]&1)put(_mm512_permutexvar_epi8(v,_mm512_load_si512(sl[zz][i].p)));return;}
     for(int m:nxt[last]){if(rem==1&&zz==0&&isH[m])continue;__m512i q=_mm512_permutexvar_epi8(v,MV[m]);if(d1[key4(q)]>rem-1)continue;if(rem==1)put(q);else self(self,q,rem-1,m);}};
   u64 left[40]={};
   for(int len=0;len<=n;len++){double z0=now();
     zz=len<=NC;if(len>NC){for(int q=0;q<NP;q++){const u64*s[8];for(int j=0;j<8;j++)s[j]=B+(size_t)PM[j][q]*2187;const u64*b=B+(size_t)q*2187;u64*d=N+(size_t)q*2187;
        for(int e=0;e<2187;e++){u64 w=b[e];if(w!=full){w|=s[0][OM[0][e]]|s[1][OM[1][e]]|s[2][OM[2][e]]|s[3][OM[3][e]]|s[4][OM[4][e]]|s[5][OM[5][e]]|s[6][OM[6][e]]|s[7][OM[7][e]];}d[e]=w;}}swap(B,N);}
     double z1=now();b+=z1-z0;
     if(len<=p)for(size_t c=0;c<cnt;c++){bit=1ull<<c;__m512i v=_mm512_loadu_si512(st[c].data());int d=d1[t1s[b0+c]];if(len==0){if(d==0)put(v);}else if(len>=d)dfs(dfs,v,len,16);flush();}
     u64 lf=0;if(len>=NC)for(size_t q=0;q<SZ;q++)lf+=__builtin_popcountll(full&~B[q]);left[len]=lf;a+=now()-z1;if(len==n-1&&lf)for(size_t q=0;q<SZ;q++){u64 w=full&~B[q];while(w){int c=__builtin_ctzll(w);w&=w-1;g16.push_back({t1s[b0+c],(u32)q});}}if(len>=NC&&!lf)break;}
   lock_guard<mutex> l(mu);for(int q=0;q<=n;q++)unc[q]+=left[q];done++;cos+=cnt;
   if(left[n])for(size_t q=0;q<SZ;q++){u64 w=full&~B[q];while(w){int c=__builtin_ctzll(w);w&=w-1;u32 rec[2]={t1s[b0+c],(u32)q};fwrite(rec,4,2,fo);}}fflush(fo);if(g16.size())fwrite(g16.data(),8,g16.size(),f16);fflush(f16);fprintf(fl,"%zu %lu %lu %lu\n",bi,left[n-2],left[n-1],left[n]);fflush(fl);
   if(done%40==0){printf("done %zu/%zu t=%.0f left>%d: %lu, >%d: %lu\n",done,nb,now()-t0,n,unc[n],n-1,unc[n-1]);fflush(stdout);}
  }lock_guard<mutex> l(mu);tw+=a;tc+=b;};
 vector<thread> th;for(int i=0;i<T;i++)th.emplace_back(work);for(auto&t:th)t.join();
 for(auto&q:unc)if(q.first>8)printf("unmarked>%d: %lu (%.3g)\n",q.first,q.second,q.second/((double)cos*SZ));
 printf("batches %zu cosets %zu wall %.1f words %.1f closure %.1f core-s\n",done,cos,now()-t0,tw,tc);fclose(fo);}
