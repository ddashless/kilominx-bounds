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
 u64 prev=0;vector<u64> cnt(NC,0);typedef pair<array<u8,8>,u64> Rw;vector<vector<Rw>> li(NC),ln(NC);mutex lm;/*nonzero rows, kept in memory while the set is small*/
 auto collect=[&](int c){ln[c].clear();par(t12.size(),8,[&](size_t A,size_t B){vector<Rw> my;for(size_t i=A;i<B;i++){bool any=false;for(size_t r=i*48*45*42;r<(i+1)*48*45*42;r++)if(D[r]){any=true;break;}if(any)each(i,[&](const int*t,size_t r){if(D[r])my.push_back({{(u8)t[0],(u8)t[1],(u8)t[2],(u8)t[3],(u8)t[4]},D[r]});});}lock_guard<mutex> l(lm);ln[c].insert(ln[c].end(),my.begin(),my.end());});};
 if(lv0==0){int fd=open(name(0).c_str(),O_RDWR|O_CREAT|O_TRUNC,0644);if(ftruncate(fd,NC*CB))abort();int q=3*cub[1];auto [id,g]=can[q];St s;for(int i=0;i<8;i++)s[i]=3*cub[i];s=conj(s,g);assert(s[1]==qs[id]);int L[60];toL(qs[id],L);int t[6];for(int i=0;i<6;i++)t[i]=L[s[i+2]];u64 v=_pext_u64(1ull<<t[5],valid(t));u8 z[8];memcpy(z,&v,8);if(pwrite(fd,z,5,id*CB+rowidx(t)*5)!=5)abort();close(fd);prev=1;cnt[id]=1;li[id].push_back({{(u8)t[0],(u8)t[1],(u8)t[2],(u8)t[3],(u8)t[4]},1ull<<t[5]});printf("0: 1\n");}
 else{int fd=open(name(lv0).c_str(),O_RDONLY);const u8*S=(const u8*)mmap(0,NC*CB,PROT_READ,MAP_SHARED,fd,0);for(int c=0;c<NC;c++){atomic<u64> n{0};par(ROWS,1<<18,[&](size_t a,size_t b){u64 s=0;for(size_t r=a;r<b;r++)s+=__builtin_popcountll(rd(S+c*CB,r));n+=s;});cnt[c]=n;prev+=n*w[c];}printf("resume level %d: %lu within\n",lv0,prev);close(fd);}
 bool havel=false;for(int lv=lv0+1;lv<=mx;lv++){int fs=open(name(lv-1).c_str(),O_RDONLY);const u8*S=(const u8*)mmap(0,NC*CB,PROT_READ,MAP_SHARED,fs,0);unlink(name(lv).c_str());int fd=open(name(lv).c_str(),O_RDWR|O_CREAT|O_TRUNC,0644);if(ftruncate(fd,NC*CB))abort();u64 tot=0;auto cnt0=cnt;bool push=prev<6000000000ull,small=(lv==1&&lv0==0)||havel,smalln=prev<12000000ull;
  for(int c=0;c<NC;c++){
   par(ROWS,1<<20,[&](size_t a,size_t b){memset(D+a,0,(b-a)*8);});
   if(small)for(auto&q:li[c]){int t[5]={q.first[0],q.first[1],q.first[2],q.first[3],q.first[4]};D[rowidx(t)]=q.second;}else par(t12.size(),8,[&](size_t A,size_t B){for(size_t i=A;i<B;i++)each(i,[&](const int*t,size_t r){u64 v=rd(S+c*CB,r);if(v)D[r]=_pdep_u64(v,valid(t));});});
   if(push){ // for every op of this chunk, walk the source chunk and set the preimages
    for(auto&o:ops[c]){u8 inv[6][64];memset(inv,0,sizeof inv);for(int i=0;i<6;i++)for(int l=0;l<54;l++)inv[i][o.f[i][l]]=l;
     if(!cnt0[o.src])continue;if(small){auto&L=li[o.src];par(L.size(),4096,[&](size_t A,size_t B){for(size_t i=A;i<B;i++){auto&t=L[i].first;u64 v=L[i].second;while(v){int l=__builtin_ctzll(v);v&=v-1;int z[6]={t[0],t[1],t[2],t[3],t[4],l},y[6];for(int k=0;k<6;k++)y[k]=inv[k][z[o.pi[k]]];u64&d=D[rowidx(y)];u64 bit=1ull<<y[5];if(!(__atomic_load_n(&d,__ATOMIC_RELAXED)&bit))__atomic_fetch_or(&d,bit,__ATOMIC_RELAXED);}}});continue;}
     par(t12.size(),8,[&](size_t A,size_t B){for(size_t i=A;i<B;i++)each(i,[&](const int*t,size_t r){u64 v=rd(S+(size_t)o.src*CB,r);if(!v)return;v=_pdep_u64(v,valid(t));while(v){int l=__builtin_ctzll(v);v&=v-1;int z[6]={t[0],t[1],t[2],t[3],t[4],l},y[6];for(int k=0;k<6;k++)y[k]=inv[k][z[o.pi[k]]];u64&d=D[rowidx(y)];u64 bit=1ull<<y[5];if(!(__atomic_load_n(&d,__ATOMIC_RELAXED)&bit))__atomic_fetch_or(&d,bit,__ATOMIC_RELAXED);}});});}
   }else{vector<Op*> os;for(auto&o:ops[c])if(o.same)os.push_back(&o);for(auto&o:ops[c])if(!o.same&&o.fastlast)os.push_back(&o);size_t nf=os.size();for(auto&o:ops[c])if(!o.fastlast)os.push_back(&o);
    par(t12.size(),1,[&](size_t A,size_t B){alignas(64) u8 id[64];for(size_t i=A;i<B;i++){const size_t r0=i*48*45*42,RN=48*45*42;static thread_local vector<array<u8,5>> tt(RN);{size_t k=0;each(i,[&](const int*t,size_t){for(int j=0;j<5;j++)tt[k][j]=t[j];k++;});}
      static thread_local vector<u32> todo;todo.clear();for(u32 k=0;k<RN;k++){int t[5]={tt[k][0],tt[k][1],tt[k][2],tt[k][3],tt[k][4]};if(D[r0+k]!=valid(t))todo.push_back(k);}
      for(size_t j=0;j<nf&&todo.size();j++){Op&o=*os[j];const u8*C=S+(size_t)o.src*CB;alignas(64) u8 ct[64];for(int x=0;x<64;x++)ct[x]=x<54?o.f[5][x]:63;__m512i P=_mm512_load_si512(ct);size_t q=0;const size_t N=todo.size();
        static thread_local vector<u32> ri;ri.resize(N);for(size_t k=0;k<N;k++){auto&t=tt[todo[k]];int y[5];for(int z=0;z<5;z++)y[o.pi[z]]=o.f[z][t[z]];size_t R=rowidx(y);ri[k]=R;_mm_prefetch((const char*)C+R*5,_MM_HINT_T0);
           if(k>=16){size_t h=k-16;auto&u=tt[todo[h]];(void)u;}}
        for(size_t k=0;k<N;k++){u32 kk=todo[k];auto&t=tt[kk];int y[5];u64 v=rd(C,ri[k]);u64&d=D[r0+kk];if(v){for(int z=0;z<5;z++)y[o.pi[z]]=o.f[z][t[z]];d|=_cvtmask64_u64(_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(_pdep_u64(v,valid(y))),P))&M54;}
          int ti[5]={t[0],t[1],t[2],t[3],t[4]};u64 V=valid(ti);d&=V;if(d!=V)todo[q++]=kk;}todo.resize(q);}
      for(u32 kk:todo){auto&t=tt[kk];int z[6]={t[0],t[1],t[2],t[3],t[4],0};u64 V=valid(z);u64&d=D[r0+kk];u64 u=V&~d;while(u){int l=__builtin_ctzll(u);u&=u-1;z[5]=l;for(size_t j=nf;j<os.size();j++){Op&o=*os[j];int y[6];for(int k=0;k<6;k++)y[o.pi[k]]=o.f[k][z[k]];size_t R=rowidx(y);u64 v=rd(S+(size_t)o.src*CB,R);if(v&&_pdep_u64(v,valid(y))>>y[5]&1){d|=1ull<<l;break;}}}}
    }});}
   if(smalln)collect(c);cnt[c]=store(fd,c);tot+=cnt[c]*w[c];if(!push)printf("  level %d chunk %d/%d t=%.0f\n",lv,c+1,NC,now()-t0);
  }
  munmap((void*)S,NC*CB);close(fs);fsync(fd);close(fd);printf("%d: %lu (left %lu) t=%.0f\n",lv,tot-prev,TOT-tot,now()-t0);prev=tot;li.swap(ln);havel=smalln;if(tot==TOT)break;}
}
