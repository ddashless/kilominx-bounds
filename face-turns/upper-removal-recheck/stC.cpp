// Independent exact search of stage 1: 8 corners of two adjacent faces (0 and N(0)), positions up to whole-puzzle rotation.
// A position is the sticker location of each piece; it is rotated so that shared corner e1 is home. Chunk = location of e2 (57 values),
// reduced by the 4 symmetries of the face pair. usage: stA dir threads startLevel maxLevel
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;typedef array<int,60> P60;
static P60 T[48],SY[120];static int FL[120],CF[20][3];
static const size_t ROWS=54ull*51*48*45*42;static const size_t CB=ROWS*5+64;static const u64 M39=(1ull<<39)-1,M54=(1ull<<54)-1;
struct Op{int src;bool same,fastlast;int pi[6];/*our coordinate i -> their coordinate*/u8 f[6][64];};
static inline u64 rd(const u8*p,size_t r){u64 v;memcpy(&v,p+5*r,8);return v&M39;}
int main(int ac,char**av){string dir=av[1];int TH=atoi(av[2]),lv0=atoi(av[3]),mx=atoi(av[4]);setlinebuf(stdout);
 {ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(auto&t:T){int a,b;f>>a>>b;for(int&x:t)f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};
 // faces 0 and 1 are adjacent. e1,e2 shared; a2,b2 the corners opposite the shared edge
 vector<int> e,a,b;for(int c=0;c<20;c++){if(has(c,0)&&has(c,1))e.push_back(c);else if(has(c,0))a.push_back(c);else if(has(c,1))b.push_back(c);}assert(e.size()==2&&a.size()==3&&b.size()==3);
 auto nb=[&](int c,int d){int n=0;for(int x:CF[c])n+=has(d,x);return n==2;};
 auto mid=[&](vector<int>&v){for(int i=0;i<3;i++)if(!nb(v[i],e[0])&&!nb(v[i],e[1])){swap(v[i],v[1]);return;}abort();};mid(a);mid(b);
 int cub[8]={e[0],e[1],a[0],a[1],a[2],b[0],b[2],b[1]};int slot[20];fill(slot,slot+20,-1);for(int i=0;i<8;i++)slot[cub[i]]=i;const int H=3*cub[0];
 int rotTo[60];for(int x=0;x<60;x++){int n=0;for(int r=0;r<120;r++)if(!FL[r]&&SY[r][x]==H)rotTo[x]=r,n++;assert(n==1);}
 vector<int> sg;for(int s=0;s<120;s++){bool ok=true;for(int c:cub)ok&=slot[SY[s][3*c]/3]>=0;if(ok)sg.push_back(s);}assert(sg.size()==4);
 auto back=[](int l,int k){return l/3*3+(l%3+3-k)%3;};
 typedef array<int,8> St;auto norm=[&](St s){auto&r=SY[rotTo[s[0]]];for(int&x:s)x=r[x];return s;};
 auto conj=[&](const St&s,int g){St o;for(int i=0;i<8;i++){int y=SY[g][3*cub[i]];/*piece i goes to piece y/3*/int l=SY[g][s[i]];o[slot[y/3]]=back(l,0);int k=y%3;/*s'(3c'+k)=l*/o[slot[y/3]]=FL[g]?l:l;o[slot[y/3]]=back(l,k);}return norm(o);};
 // chunks
 vector<int> qs;map<int,int> qi;map<int,pair<int,int>> can;vector<int> w;
 for(int q=0;q<60;q++){if(q/3==cub[0]||qi.count(q))continue;/*orbit of q under the symmetries: depends on e1,e2 only*/set<int> ob;auto img=[&](int q2,int g){St s;s.fill(0);s[0]=H;s[1]=q2;int y0=SY[g][3*cub[0]],y1=SY[g][3*cub[1]];St o;o.fill(0);o[slot[y0/3]]=back(SY[g][H],y0%3);o[slot[y1/3]]=back(SY[g][q2],y1%3);return norm(o)[1];};
   for(int g:sg)ob.insert(img(q,g));for(int z:ob)qi[z]=-2;int id=qs.size();qs.push_back(q);w.push_back(ob.size());for(int z:ob){for(int g:sg)if(img(z,g)==q){can[z]={id,g};break;}assert(can.count(z));}}
 assert(can.size()==57);int NC=qs.size();printf("chunks %d, %.1f GB per level\n",NC,NC*CB/1e9);
 // local numbering of the 54 free stickers for a given e2 location
 auto toL=[&](int q,int*L){int n=0;for(int c=0;c<20;c++)for(int k=0;k<3;k++)L[3*c+k]=(c==cub[0]||c==q/3)?-1:n++;assert(n==54);};
 // op: our state s in chunk qd -> canonical image of (turn m applied, then symmetry g)
 auto mkop=[&](int qd,int m){int t0=T[m][H];auto&R=SY[rotTo[t0]];int q1=R[T[m][qd]];auto [id,g]=can[q1];Op o;o.src=id;
   St base;base.fill(0);auto apply=[&](const St&s){St z;for(int i=0;i<8;i++)z[i]=T[m][s[i]];return conj(norm(z),g);};
   int Ld[60],Ls[60],inv[54];toL(qd,Ld);toL(qs[id],Ls);for(int x=0;x<60;x++)if(Ld[x]>=0)inv[Ld[x]]=x;
   memset(o.f,63,sizeof o.f);for(int l=0;l<54;l++){St s;s[0]=H;s[1]=qd;for(int i=2;i<8;i++)s[i]=inv[l];St z=apply(s);assert(z[0]==H&&z[1]==qs[id]);
     for(int i=2;i<8;i++){int y=slot[SY[g][3*cub[i]]/3];assert(y>=2);o.pi[i-2]=y-2;o.f[i-2][l]=Ls[z[y]];assert(Ls[z[y]]>=0);}}
   o.same=true;for(int i=0;i<6;i++)o.same&=o.pi[i]==i;o.fastlast=o.pi[5]==5;return o;};
 vector<vector<Op>> ops(NC);for(int c=0;c<NC;c++)for(int m=0;m<48;m++)ops[c].push_back(mkop(qs[c],m));
 // images of our own chunk states under the symmetries fixing the chunk are covered because the stored set is symmetric
 auto rowidx=[](const int*t){static const int B[5]={54,51,48,45,42};size_t r=0;for(int i=0;i<5;i++){int v=t[i];for(int j=0;j<i;j++)v-=3*(t[j]/3<t[i]/3);r=r*B[i]+v;}return r;};
 auto valid=[](const int*t){u64 v=M54;for(int i=0;i<5;i++)v&=~(7ull<<t[i]/3*3);return v;};
 auto par=[&](size_t N,size_t ch,auto fn){atomic<size_t> ix{0};vector<thread> th;for(int k=0;k<TH;k++)th.emplace_back([&]{while(1){size_t a=ix.fetch_add(ch);if(a>=N)break;fn(a,min(N,a+ch));}});for(auto&t:th)t.join();};
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 const u64 TOT=57ull*ROWS*39;auto name=[&](int l){return dir+"/L"+to_string(l%2)+".bin";};
 u64*D=(u64*)mmap(0,ROWS*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(D,ROWS*8,MADV_HUGEPAGE);
 vector<array<int,2>> t12;for(int x=0;x<54;x++)for(int y=0;y<54;y++)if(x/3!=y/3)t12.push_back({x,y});assert(t12.size()==54*51);
 auto store=[&](int fd,int c){atomic<u64> n{0};par(t12.size(),8,[&](size_t a,size_t b){vector<u8> buf(48*45*42*5+8);u64 s=0;for(size_t i=a;i<b;i++){size_t r=i*48*45*42,o=0;int t[5]={t12[i][0],t12[i][1]};
     for(t[2]=0;t[2]<54;t[2]++){if(t[2]/3==t[0]/3||t[2]/3==t[1]/3)continue;for(t[3]=0;t[3]<54;t[3]++){if(t[3]/3==t[0]/3||t[3]/3==t[1]/3||t[3]/3==t[2]/3)continue;for(t[4]=0;t[4]<54;t[4]++){if(t[4]/3==t[0]/3||t[4]/3==t[1]/3||t[4]/3==t[2]/3||t[4]/3==t[3]/3)continue;u64 v=_pext_u64(D[r+o],valid(t));memcpy(&buf[o*5],&v,8);s+=__builtin_popcountll(v);o++;}}}
     assert(o==48*45*42);if(pwrite(fd,buf.data(),o*5,(size_t)c*CB+r*5)!=(ssize_t)(o*5))abort();}n+=s;});return n.load();};
 auto each=[&](size_t i,auto fn){int t[5]={t12[i][0],t12[i][1]};size_t r=i*48*45*42;for(t[2]=0;t[2]<54;t[2]++){if(t[2]/3==t[0]/3||t[2]/3==t[1]/3)continue;for(t[3]=0;t[3]<54;t[3]++){if(t[3]/3==t[0]/3||t[3]/3==t[1]/3||t[3]/3==t[2]/3)continue;for(t[4]=0;t[4]<54;t[4]++){if(t[4]/3==t[0]/3||t[4]/3==t[1]/3||t[4]/3==t[2]/3||t[4]/3==t[3]/3)continue;fn(t,r++);}}}};
 map<pair<int,int>,u64> pg;{ifstream f(dir+"/prog");int l,c;u64 n;string z;while(f>>l>>c>>n>>z&&z=="ok")pg[{l,c}]=n;}
 auto note=[&](int l,int c,u64 n){FILE*f=fopen((dir+"/prog").c_str(),"a");fprintf(f,"%d %d %lu ok\n",l,c,n);fflush(f);fsync(fileno(f));fclose(f);pg[{l,c}]=n;};
 u64 prev=0;vector<u64> cnt(NC,0);typedef pair<array<u8,8>,u64> Rw;vector<vector<Rw>> li(NC),ln(NC);mutex lm;/*nonzero rows, kept in memory while the set is small*/
 auto collect=[&](int c){ln[c].clear();par(t12.size(),8,[&](size_t A,size_t B){vector<Rw> my;for(size_t i=A;i<B;i++){bool any=false;for(size_t r=i*48*45*42;r<(i+1)*48*45*42;r++)if(D[r]){any=true;break;}if(any)each(i,[&](const int*t,size_t r){if(D[r])my.push_back({{(u8)t[0],(u8)t[1],(u8)t[2],(u8)t[3],(u8)t[4]},D[r]});});}lock_guard<mutex> l(lm);ln[c].insert(ln[c].end(),my.begin(),my.end());});};
 if(lv0==0){int fd=open(name(0).c_str(),O_RDWR|O_CREAT|O_TRUNC,0644);if(ftruncate(fd,NC*CB))abort();int q=3*cub[1];auto [id,g]=can[q];St s;for(int i=0;i<8;i++)s[i]=3*cub[i];s=conj(s,g);assert(s[1]==qs[id]);int L[60];toL(qs[id],L);int t[6];for(int i=0;i<6;i++)t[i]=L[s[i+2]];u64 v=_pext_u64(1ull<<t[5],valid(t));u8 z[8];memcpy(z,&v,8);if(pwrite(fd,z,5,id*CB+rowidx(t)*5)!=5)abort();close(fd);prev=1;cnt[id]=1;li[id].push_back({{(u8)t[0],(u8)t[1],(u8)t[2],(u8)t[3],(u8)t[4]},1ull<<t[5]});printf("0: 1\n");}
 else if(ac>5){int fd=open(name(lv0).c_str(),O_RDWR|O_CREAT|O_TRUNC,0644);if(ftruncate(fd,NC*CB))abort();close(fd);FILE*f=fopen(av[5],"rb");vector<u64> K(1<<20);size_t n,cls=0;vector<vector<pair<u64,u64>>> z(NC);/*row<<..,packed t*/map<int,int> cid;for(int c=0;c<NC;c++)cid[qs[c]]=c;vector<array<int,60>> Ls(NC);for(int c=0;c<NC;c++)toL(qs[c],Ls[c].data());
   vector<int> so;for(int c=0;c<20;c++)if(has(c,0)||has(c,1))so.push_back(c);
   while((n=fread(K.data(),8,K.size(),f)))for(size_t i=0;i<n;i++){St s;for(int j=0;j<8;j++)s[slot[so[j]]]=K[i]>>6*j&63;cls++;s=norm(s);for(int g:sg){St o=conj(s,g);auto it=cid.find(o[1]);if(it==cid.end())continue;int c=it->second;u64 q=0;for(int j=0;j<6;j++)q=q<<6|(u64)Ls[c][o[j+2]];z[c].push_back({q>>6,1ull<<(q&63)});}}
   fclose(f);prev=0;for(int c=0;c<NC;c++){sort(z[c].begin(),z[c].end());for(auto&q:z[c]){array<u8,8> t{};for(int j=0;j<5;j++)t[j]=q.first>>6*(4-j)&63;if(li[c].size()&&li[c].back().first==t)li[c].back().second|=q.second;else li[c].push_back({t,q.second});}for(auto&q:li[c])cnt[c]+=__builtin_popcountll(q.second);prev+=cnt[c]*w[c];vector<pair<u64,u64>>().swap(z[c]);}
   printf("seeded level %d: %zu classes, %lu cosets\n",lv0,cls,prev);}
 else{if(lv0<8)abort();/*resuming is only for the pull levels*/prev=~0ull>>1;printf("resume from level %d\n",lv0);}
 alignas(64) static u8 red[3][48*45*42+64],dv[64];for(int x=0;x<64;x++)dv[x]=x/3;{size_t n=0;for(int x=0;x<48;x++)for(int y=0;y<48;y++)if(y/3!=x/3)for(int z=0;z<48;z++)if(z/3!=x/3&&z/3!=y/3)red[0][n]=x,red[1][n]=y,red[2][n]=z,n++;assert(n==48*45*42);}
 const __m512i DV=_mm512_load_si512(dv);
 auto rowv=[&](const __m512i*y,u32*R){__m512i c[5],v[5];for(int i=0;i<5;i++)c[i]=_mm512_permutexvar_epi8(y[i],DV);const __m512i th=_mm512_set1_epi8(3);static const int B[5]={54,51,48,45,42};alignas(64) u8 b[5][64];
  for(int i=0;i<5;i++){v[i]=y[i];for(int j=0;j<i;j++)v[i]=_mm512_mask_sub_epi8(v[i],_mm512_cmplt_epu8_mask(c[j],c[i]),v[i],th);_mm512_store_si512(b[i],v[i]);}
  for(int q=0;q<64;q+=16){__m512i r=_mm512_cvtepu8_epi32(_mm_load_si128((__m128i*)(b[0]+q)));for(int i=1;i<5;i++)r=_mm512_add_epi32(_mm512_mullo_epi32(r,_mm512_set1_epi32(B[i])),_mm512_cvtepu8_epi32(_mm_load_si128((__m128i*)(b[i]+q))));_mm512_storeu_si512(R+q,r);}};
 auto valv=[&](const __m512i*y,u64*V){alignas(64) u8 b[5][64];for(int i=0;i<5;i++)_mm512_store_si512(b[i],_mm512_permutexvar_epi8(y[i],DV));for(int q=0;q<64;q+=8){__m512i m=_mm512_setzero_si512();for(int i=0;i<5;i++){__m512i c=_mm512_cvtepu8_epi64(_mm_loadl_epi64((__m128i*)(b[i]+q)));c=_mm512_add_epi64(c,_mm512_add_epi64(c,c));m=_mm512_or_si512(m,_mm512_sllv_epi64(_mm512_set1_epi64(7),c));}_mm512_storeu_si512(V+q,_mm512_andnot_si512(m,_mm512_set1_epi64(M54)));}};
 auto pull=[&](u64*D,vector<Op*> os,const u8*C){size_t nf=stable_partition(os.begin(),os.end(),[](Op*o){return o->fastlast;})-os.begin();stable_partition(os.begin(),os.begin()+nf,[](Op*o){return o->same;});
    par(t12.size(),2,[&](size_t A,size_t B){const size_t RN=48*45*42;for(size_t i=A;i<B;i++){int t0=t12[i][0],t1=t12[i][1];alignas(64) u8 ex[64]={0};{int n=0;for(int x=0;x<54;x++)if(x/3!=t0/3&&x/3!=t1/3)ex[n++]=x;}const __m512i EX=_mm512_load_si512(ex);u64*Di=D+i*RN;
      for(size_t j=0;j<nf;j++){Op&o=*os[j];__m512i F[6];alignas(64) u8 ct[64];for(int z=0;z<6;z++){for(int x=0;x<64;x++)ct[x]=x<54?o.f[z][x]:63;F[z]=_mm512_load_si512(ct);}
        struct Bt{u32 R[64];u64 V[64],W[64];size_t k;int n;};alignas(64) Bt bt[2];int h=0;bool pend[2]={false,false};
        auto fin=[&](Bt&q){for(int x=0;x<q.n;x++){u64&d=Di[q.k+x];if(d==q.V[x])continue;u64 v=rd(C,q.R[x]);if(v)d|=_cvtmask64_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(_pdep_u64(v,q.W[x])),F[5]))&q.V[x];}};
        for(size_t k=0;k<RN;k+=64){Bt&q=bt[h];if(pend[h])fin(q);pend[h]=false;__m512i t[5]={_mm512_set1_epi8(t0),_mm512_set1_epi8(t1),_mm512_permutexvar_epi8(_mm512_loadu_si512(&red[0][k]),EX),_mm512_permutexvar_epi8(_mm512_loadu_si512(&red[1][k]),EX),_mm512_permutexvar_epi8(_mm512_loadu_si512(&red[2][k]),EX)};
          q.k=k;q.n=min<size_t>(64,RN-k);valv(t,q.V);bool full=true;for(int x=0;x<q.n;x++)full&=Di[k+x]==q.V[x];if(full)continue;
          __m512i y[5];for(int z=0;z<5;z++)y[o.pi[z]]=_mm512_permutexvar_epi8(t[z],F[z]);rowv(y,q.R);valv(y,q.W);for(int x=0;x<q.n;x++)_mm_prefetch((const char*)C+(size_t)q.R[x]*5,_MM_HINT_T0);pend[h]=true;h^=1;}
        if(pend[h])fin(bt[h]);if(pend[h^1])fin(bt[h^1]);}}});
    // ops whose last coordinate is another of our pieces k: 54x54 blocks over (t_k, last), read as source rows and transposed
    
    for(size_t j=nf;j<os.size();j++){Op&o=*os[j];int k=0;while(o.pi[k]!=5)k++;assert(k<5);int ot[4],no=0;for(int z=0;z<5;z++)if(z!=k)ot[no++]=z;alignas(64) u8 ct[64];for(int x=0;x<64;x++)ct[x]=x<54?o.f[k][x]:63;__m512i P=_mm512_load_si512(ct);for(int x=0;x<64;x++)ct[x]=x<54?o.f[5][x]:63;const __m512i F5=_mm512_load_si512(ct);for(int x=0;x<64;x++)ct[x]=x;const __m512i IOTA=_mm512_load_si512(ct);
     par(t12.size(),4,[&](size_t A,size_t B){for(size_t i=A;i<B;i++){int t[6];t[ot[0]]=t12[i][0];t[ot[1]]=t12[i][1];for(int a=0;a<54;a++){if(a/3==t[ot[0]]/3||a/3==t[ot[1]]/3)continue;t[ot[2]]=a;for(int b=0;b<54;b++){if(b/3==t[ot[0]]/3||b/3==t[ot[1]]/3||b/3==a/3)continue;t[ot[3]]=b;
       u64 F=M54;for(int z=0;z<4;z++)F&=~(7ull<<t[ot[z]]/3*3);alignas(64) u32 R[64];u64 need=0,Vv[54];for(u64 q=F;q;q&=q-1){int x=__builtin_ctzll(q);t[k]=x;Vv[x]=F&~(7ull<<x/3*3);}{__m512i tv[5];for(int z=0;z<5;z++)tv[z]=z==k?IOTA:_mm512_set1_epi8(t[z]);rowv(tv,R);}for(u64 q=F;q;q&=q-1){int x=__builtin_ctzll(q);__builtin_prefetch(D+R[x]);}
       for(u64 q=F;q;q&=q-1){int x=__builtin_ctzll(q);need|=Vv[x]&~D[R[x]];}if(!need)continue;
       u64 W[64];memset(W,0,sizeof W);int y[6];for(int z=0;z<4;z++)y[o.pi[ot[z]]]=o.f[ot[z]][t[ot[z]]];alignas(64) u32 Q[64];alignas(64) u64 Yv[64];{__m512i yv[5];for(int z=0;z<5;z++)yv[z]=z==o.pi[5]?F5:_mm512_set1_epi8(y[z]);rowv(yv,Q);valv(yv,Yv);}for(u64 q=need;q;q&=q-1){int x=__builtin_ctzll(q);_mm_prefetch((const char*)C+(size_t)Q[x]*5,_MM_HINT_T0);}
       for(u64 q=need;q;q&=q-1){int x=__builtin_ctzll(q);u64 v=rd(C,Q[x]);if(!v)continue;W[x]=_cvtmask64_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(_pdep_u64(v,Yv[x])),P))&M54;}
       {u64 m=0x00000000FFFFFFFFull;for(int j2=32;j2;j2>>=1,m^=m<<j2)for(int x=0;x<64;x=((x|j2)+1)&~j2){u64 z=((W[x]>>j2)^W[x|j2])&m;W[x]^=z<<j2;W[x|j2]^=z;}}
       for(u64 q=F;q;q&=q-1){int x=__builtin_ctzll(q);u64 v=W[x]&Vv[x];if(v&~D[R[x]])D[R[x]]|=v;}
     }}}});}
 };
 vector<vector<pair<u32,u8>>> xs(NC);if(ac>6){/*more safe classes, added when level lv0+1 is stored*/FILE*f=fopen(av[6],"rb");vector<u64> K(1<<20);size_t n,cls=0;map<int,int> cid;for(int c=0;c<NC;c++)cid[qs[c]]=c;vector<array<int,60>> Ls(NC);for(int c=0;c<NC;c++)toL(qs[c],Ls[c].data());vector<int> so;for(int c=0;c<20;c++)if(has(c,0)||has(c,1))so.push_back(c);
   while((n=fread(K.data(),8,K.size(),f)))for(size_t i=0;i<n;i++){St s;for(int j=0;j<8;j++)s[slot[so[j]]]=K[i]>>6*j&63;cls++;s=norm(s);for(int g:sg){St o=conj(s,g);auto it=cid.find(o[1]);if(it==cid.end())continue;int c=it->second,q[6];for(int j=0;j<6;j++)q[j]=Ls[c][o[j+2]];xs[c].push_back({(u32)rowidx(q),(u8)q[5]});}}fclose(f);printf("extra safe classes for level %d: %zu\n",lv0+1,cls);}
 bool havel=ac>5;for(int lv=lv0+1;lv<=mx;lv++){int fs=open(name(lv-1).c_str(),O_RDONLY);const u8*S=(const u8*)mmap(0,NC*CB,PROT_READ,MAP_SHARED,fs,0);bool part=false;for(int c=0;c<NC;c++)part|=lv0&&pg.count({lv,c});if(!part)unlink(name(lv).c_str());int fd=open(name(lv).c_str(),O_RDWR|O_CREAT,0644);if(ftruncate(fd,NC*CB))abort();u64 tot=0;auto cnt0=cnt;bool push=prev<6000000000ull,small=(lv==1&&lv0==0)||havel,smalln=prev<20000000ull;
  if(!push){const int G=5;u8*bf[2];for(auto&x:bf){x=(u8*)mmap(0,CB+4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(x,CB+4096,MADV_HUGEPAGE);}
   auto load=[&](u8*x,int c){vector<thread> th;for(int k=0;k<4;k++)th.emplace_back([&,k]{size_t a=CB/4*k,e=k==3?CB:CB/4*(k+1);while(a<e){ssize_t g=pread(fs,x+a,min<size_t>(e-a,8<<20),c*CB+a);if(g<=0)abort();a+=g;}});for(auto&t:th)t.join();posix_fadvise(fs,c*CB,CB,POSIX_FADV_DONTNEED);};
   vector<int> all;for(int c=0;c<NC;c++)if(part&&pg.count({lv,c})){cnt[c]=pg[{lv,c}];tot+=cnt[c]*w[c];}else all.push_back(c);
   for(size_t g=0;g<all.size();g+=G){vector<int> gr(all.begin()+g,all.begin()+min(all.size(),g+G));vector<u64*> Ds;for(size_t q=0;q<gr.size();q++){u64*d=q?(u64*)mmap(0,ROWS*8,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0):D;if(q)madvise(d,ROWS*8,MADV_HUGEPAGE);par(ROWS,1<<20,[&](size_t a,size_t b){memset(d+a,0,(b-a)*8);});Ds.push_back(d);}
    vector<int> od=gr;for(int c=0;c<NC;c++)if(find(gr.begin(),gr.end(),c)==gr.end())od.push_back(c);load(bf[0],od[0]);
    for(size_t k=0;k<od.size();k++){const u8*C=bf[k%2];thread pre;if(k+1<od.size())pre=thread([&,k]{load(bf[(k+1)%2],od[k+1]);});
     for(size_t q=0;q<gr.size();q++){if(gr[q]==od[k]){atomic<u64> pn{0};par(ROWS,1<<18,[&](size_t a,size_t b){u64 z=0;for(size_t r=a;r<b;r++)z+=__builtin_popcountll(rd(C,r));pn+=z;});if(!pg.count({lv-1,od[k]}))note(lv-1,od[k],pn);else if(pg[{lv-1,od[k]}]!=pn){puts("SAVED CHUNK DAMAGED");abort();}par(t12.size(),8,[&](size_t A,size_t B){for(size_t i=A;i<B;i++)each(i,[&](const int*t,size_t r){u64 v=rd(C,r);if(v)Ds[q][r]|=_pdep_u64(v,valid(t));});});}vector<Op*> os;for(auto&o:ops[gr[q]])if(o.src==od[k])os.push_back(&o);if(os.size())pull(Ds[q],os,C);}
     if(pre.joinable())pre.join();printf("   level %d group %zu source %zu t=%.0f\n",lv,g/G,k+1,now()-t0);}
    u64*D0=D;for(size_t q=0;q<gr.size();q++){int c=gr[q];D=Ds[q];cnt[c]=store(fd,c);D=D0;tot+=cnt[c]*w[c];if(q)munmap(Ds[q],ROWS*8);}
    fsync(fd);for(int c:gr)note(lv,c,cnt[c]);posix_fadvise(fd,0,0,POSIX_FADV_DONTNEED);printf("  level %d chunks %d-%d stored t=%.0f\n",lv,gr[0],gr.back(),now()-t0);}
   for(auto x:bf)munmap(x,CB+4096);if(lv==lv0+1){prev=0;for(int c=0;c<NC;c++)prev+=pg.at({lv-1,c})*w[c];printf("level %d total within: %lu\n",lv-1,prev);}
  }else for(int c=0;c<NC;c++){
   par(ROWS,1<<20,[&](size_t a,size_t b){memset(D+a,0,(b-a)*8);});
   if(small)for(auto&q:li[c]){int t[5]={q.first[0],q.first[1],q.first[2],q.first[3],q.first[4]};D[rowidx(t)]=q.second;}else par(t12.size(),8,[&](size_t A,size_t B){for(size_t i=A;i<B;i++)each(i,[&](const int*t,size_t r){u64 v=rd(S+c*CB,r);if(v)D[r]=_pdep_u64(v,valid(t));});});
   if(push){ // for every op of this chunk, walk the source chunk and set the preimages
    for(auto&o:ops[c]){u8 inv[6][64];memset(inv,0,sizeof inv);for(int i=0;i<6;i++)for(int l=0;l<54;l++)inv[i][o.f[i][l]]=l;
     if(!cnt0[o.src])continue;if(small){auto&L=li[o.src];par(L.size(),4096,[&](size_t A,size_t B){for(size_t i=A;i<B;i++){auto&t=L[i].first;u64 v=L[i].second;while(v){int l=__builtin_ctzll(v);v&=v-1;int z[6]={t[0],t[1],t[2],t[3],t[4],l},y[6];for(int k=0;k<6;k++)y[k]=inv[k][z[o.pi[k]]];u64&d=D[rowidx(y)];u64 bit=1ull<<y[5];if(!(__atomic_load_n(&d,__ATOMIC_RELAXED)&bit))__atomic_fetch_or(&d,bit,__ATOMIC_RELAXED);}}});continue;}
     par(t12.size(),8,[&](size_t A,size_t B){for(size_t i=A;i<B;i++)each(i,[&](const int*t,size_t r){u64 v=rd(S+(size_t)o.src*CB,r);if(!v)return;v=_pdep_u64(v,valid(t));while(v){int l=__builtin_ctzll(v);v&=v-1;int z[6]={t[0],t[1],t[2],t[3],t[4],l},y[6];for(int k=0;k<6;k++)y[k]=inv[k][z[o.pi[k]]];u64&d=D[rowidx(y)];u64 bit=1ull<<y[5];if(!(__atomic_load_n(&d,__ATOMIC_RELAXED)&bit))__atomic_fetch_or(&d,bit,__ATOMIC_RELAXED);}});});}
   }
   if(lv==lv0+1){for(auto&q:xs[c])D[q.first]|=1ull<<q.second;vector<pair<u32,u8>>().swap(xs[c]);}
   if(smalln)collect(c);cnt[c]=store(fd,c);tot+=cnt[c]*w[c];if(lv0){fsync(fd);note(lv,c,cnt[c]);}if(0)printf("  level %d chunk %d/%d t=%.0f\n",lv,c+1,NC,now()-t0);
  }
  munmap((void*)S,NC*CB);close(fs);fsync(fd);close(fd);printf("%d: %lu (left %lu) t=%.0f\n",lv,tot-prev,TOT-tot,now()-t0);prev=tot;li.swap(ln);havel=smalln;if(tot==TOT)break;}
}
