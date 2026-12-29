// Independent check of stage 2: every position of the 12 corners not on faces 0,1, moved only by the 4 faces that miss those 8 corners.
// Elements are maps of 36 stickers. H=<u,l> (the two faces adjacent to all the others) acts on 8 corners. Left cosets gH <-> images of the
// other 4 corners. 64 cosets at once, one bit each. S_d(gH) = S_{d-1} closed under one H turn, plus words of length d ending in a non-H turn.
// usage: stB n p threads firstBatch lastBatch outprefix [cosetlist]
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <mutex>
#include <sys/mman.h>
#include <unistd.h>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;typedef uint16_t u16;
static int CF[20][3],TF[48];static int T[48][60],SY[120][60],FL[120];
int main(int ac,char**av){int n=atoi(av[1]),p=atoi(av[2]),TH=atoi(av[3]);long b0=atol(av[4]),b1=atol(av[5]);string out=av[6];setlinebuf(stdout);
 {ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(int i=0;i<48;i++){int w;f>>TF[i]>>w;for(int&x:T[i])f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};auto adj=[&](int a,int b){int k=0;for(int c=0;c<20;c++)k+=has(c,a)&&has(c,b);return a!=b&&k==2;};
 vector<int> K;for(int f=0;f<12;f++){bool ok=true;for(int c=0;c<20;c++)if(has(c,f)&&(has(c,0)||has(c,1)))ok=false;if(ok)K.push_back(f);}assert(K.size()==4);
 vector<int> hub,rim;for(int f:K){int k=0;for(int g:K)k+=adj(f,g);(k==3?hub:rim).push_back(f);}assert(hub.size()==2&&rim.size()==2&&!adj(rim[0],rim[1]));
 int nw[20];fill(nw,nw+20,-1);int k=0;for(int c=0;c<20;c++)if(has(c,hub[0])||has(c,hub[1]))nw[c]=k++;assert(k==8);for(int c=0;c<20;c++)if(nw[c]<0&&!has(c,0)&&!has(c,1))nw[c]=k++;assert(k==12);
 // generators on 36 stickers. type: 0/1 hub faces, 2/3 rim faces
 struct Mv{u8 a[36],inv[36];int f;};vector<Mv> G;for(int i=0;i<48;i++){int f=-1;for(int j=0;j<2;j++){if(TF[i]==hub[j])f=j;if(TF[i]==rim[j])f=2+j;}if(f<0)continue;Mv m;m.f=f;for(int c=0;c<20;c++)for(int q=0;q<3;q++){int y=T[i][3*c+q];if(nw[c]<0){assert(y==3*c+q);continue;}m.a[3*nw[c]+q]=3*nw[y/3]+y%3;}for(int s=0;s<36;s++)m.inv[m.a[s]]=s;G.push_back(m);}
 assert(G.size()==16);sort(G.begin(),G.end(),[](const Mv&a,const Mv&b){return a.f<b.f;}); // 0..7 are H turns
 // coset graph: images of stickers 24,27,30,33 (corners 8..11)
 vector<int> cid(36*36*36*36,-1);vector<array<u8,4>> cs;for(int a=0;a<36;a++)for(int b=0;b<36;b++)for(int c=0;c<36;c++)for(int d=0;d<36;d++){int A=a/3,B=b/3,C=c/3,D=d/3;if(A==B||A==C||A==D||B==C||B==D||C==D)continue;cid[((a*36+b)*36+c)*36+d]=cs.size();cs.push_back({(u8)a,(u8)b,(u8)c,(u8)d});}
 const u32 NC=cs.size();assert(NC==962280);auto CI=[&](int a,int b,int c,int d){return cid[((a*36+b)*36+c)*36+d];};
 // nb[x][m] = coset of m^-1 x, with its distance to H in the top bits
 vector<array<u32,16>> nb(NC);for(u32 x=0;x<NC;x++)for(int m=0;m<16;m++)nb[x][m]=CI(G[m].inv[cs[x][0]],G[m].inv[cs[x][1]],G[m].inv[cs[x][2]],G[m].inv[cs[x][3]]);
 const u32 home=CI(24,27,30,33);vector<u8> ds(NC,99);{vector<u32> q{home};ds[home]=0;for(size_t i=0;i<q.size();i++)for(u32 y:nb[q[i]])if(ds[y]==99)ds[y]=ds[q[i]]+1,q.push_back(y);assert(q.size()==NC);}
 for(auto&r:nb)for(u32&y:r)y|=(u32)ds[y]<<24;
 // symmetries that keep the four faces: conjugation
 vector<array<int,36>> sg;vector<int> sf;for(int s=0;s<120;s++){array<int,36> q;bool ok=true;for(int c=0;c<20&&ok;c++)if(nw[c]>=0)for(int j=0;j<3;j++){int y=SY[s][3*c+j];if(nw[y/3]<0||(nw[c]<8)!=(nw[y/3]<8)){ok=false;break;}q[3*nw[c]+j]=3*nw[y/3]+y%3;}if(ok)sg.push_back(q);}
 assert(sg.size()==4);auto conjC=[&](u32 x,const array<int,36>&s){int im[4];for(int i=0;i<4;i++)for(int j=0;j<3;j++){int y=s[24+3*i+j];if(y%3==0){int l=cs[x][i];im[y/3-8]=s[l/3*3+(l%3+j)%3];}}return (u32)CI(im[0],im[1],im[2],im[3]);};
 vector<u32> cl;u64 wt=0;vector<u8> wgt(NC,0);for(u32 x=0;x<NC;x++){set<u32> o;for(auto&s:sg)o.insert(conjC(x,s));if(*o.begin()==x)cl.push_back(x),wgt[x]=o.size(),wt+=o.size();}assert(wt==NC);
 if(ac>7&&string(av[7])!="-"){cl.clear();ifstream f(av[7]);u32 x;while(f>>x)cl.push_back(x);}else{mt19937 r(20261226);shuffle(cl.begin(),cl.end(),r);}
 long NB=(cl.size()+63)/64;b1=min(b1,NB);printf("cosets %zu, batches %ld, doing %ld..%ld\n",cl.size(),NB,b0,b1);
 // numbering of H: 8 corners. first four images give 0..1679, order of the other four gives 0..23, parity removes a factor 2
 vector<u16> LA(4096,0),LB(4096,0);{int c=0;for(int v=0;v<4096;v++){int a[4]={v&7,v>>3&7,v>>6&7,v>>9&7};if(a[0]==a[1]||a[0]==a[2]||a[0]==a[3]||a[1]==a[2]||a[1]==a[3]||a[2]==a[3])continue;LA[v]=12*c++;
   int r=6*((a[1]<a[0])+(a[2]<a[0])+(a[3]<a[0]))+2*((a[2]<a[1])+(a[3]<a[1]))+(a[3]<a[2]);LB[v]=r>>1;}assert(c==1680);}
 const int NP=20160,NO=2187;vector<array<u8,8>> perm(NP);{array<u8,8> a;iota(a.begin(),a.end(),0);vector<char> seen(NP,0);int c=0;do{int s=0;for(int i=0;i<8;i++)for(int j=0;j<i;j++)s^=a[j]>a[i];if(s)continue;int z=LA[a[0]|a[1]<<3|a[2]<<6|a[3]<<9]+LB[a[4]|a[5]<<3|a[6]<<6|a[7]<<9];assert(!seen[z]);seen[z]=1;perm[z]=a;c++;}while(next_permutation(a.begin(),a.end()));assert(c==NP);}
 static u16 PM[8][20160];static int32_t OM[8][2192];for(int m=0;m<8;m++){for(int i=0;i<NP;i++){int a[8];for(int c=0;c<8;c++)a[c]=perm[i][G[m].a[3*c]/3];PM[m][i]=LA[a[0]|a[1]<<3|a[2]<<6|a[3]<<9]+LB[a[4]|a[5]<<3|a[6]<<6|a[7]<<9];}
   for(int o=0;o<NO;o++){int t[8],y=o,s=0;for(int i=0;i<7;i++){t[i]=y%3;y/=3;s+=t[i];}t[7]=(21-s)%3;int z=0,w=1;for(int c=0;c<7;c++){int y2=G[m].a[3*c];z+=w*((t[y2/3]+y2%3)%3);w*=3;}OM[m][o]=z;}for(int o=NO;o<2192;o++)OM[m][o]=0;}
 alignas(64) u8 pos[64]={},tw[64]={},mvb[16][64];for(int s=0;s<24;s++)pos[s]=s/3,tw[s]=s%3;for(int m=0;m<16;m++)for(int s=0;s<64;s++)mvb[m][s]=s<36?G[m].a[s]:s;
 alignas(16) u8 pick[16]={0,3,6,9,12,15,18,21,255,255,255,255,255,255,255,255};

 const int LS=ac>8?atoi(av[8]):6;vector<vector<u32>> SI(LS+1);vector<vector<array<u8,8>>> SW(LS+1);{double t=0;for(int L=1;L<=LS;L++){SI[L].assign((size_t)NC+1,0);auto run=[&](auto cb){array<u8,36> id;iota(id.begin(),id.end(),0);auto rec=[&](auto&&self,const array<u8,36>&M,int k,int last,int first)->void{for(int m=0;m<16;m++){int f=G[m].f;if(f==last||(f==2&&last==3))continue;if(k==L-1&&f<2)continue;array<u8,36> Q;for(int s=0;s<36;s++)Q[s]=M[G[m].a[s]];int ff=k?first:f;if(k==L-1)cb(Q,ff);else self(self,Q,k+1,f,ff);}};rec(rec,id,0,9,0);};
   run([&](const array<u8,36>&Q,int f){SI[L][(size_t)CI(Q[24],Q[27],Q[30],Q[33])+1]++;});for(size_t i=1;i<SI[L].size();i++)SI[L][i]+=SI[L][i-1];SW[L].resize(SI[L].back()+8);auto at=SI[L];run([&](const array<u8,36>&Q,int f){auto&e=SW[L][at[(size_t)CI(Q[24],Q[27],Q[30],Q[33])]++];for(int c=0;c<8;c++)e[c]=Q[3*c];});printf("words of length %d: %u\n",L,SI[L].back());}}
 alignas(64) static u32 TAB[8192];for(int v=0;v<4096;v++)TAB[v]=(u32)LA[v]*NO,TAB[4096+v]=(u32)LB[v]*NO;
 const size_t SZ=(size_t)NP*NO;atomic<long> ix{b0};mutex mu;map<int,u64> un;auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();u64 leftT=0;
 set<long> dn;long keep=0;{ifstream f(out+".log");string ln;while(getline(f,ln)){long b,z;if(sscanf(ln.c_str(),"batch %ld end %ld",&b,&z)==2&&ln.find("sec")!=string::npos)dn.insert(b),keep=max(keep,z);}}{FILE*f=fopen((out+".left").c_str(),"ab");fclose(f);if(truncate((out+".left").c_str(),keep))abort();}printf("already done: %zu batches, %ld bytes kept\n",dn.size(),keep);
 FILE*fo=fopen((out+".left").c_str(),"ab"),*fl=fopen((out+".log").c_str(),"a");
 auto work=[&]{auto al=[&]{u64*q=(u64*)mmap(0,SZ*8+1048576,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(q,SZ*8+1048576,MADV_HUGEPAGE);return q;};u64*B=al(),*N=al();
  __m512i Vp=_mm512_load_si512(pos),Vt=_mm512_load_si512(tw),MV[16];for(int m=0;m<16;m++)MV[m]=_mm512_load_si512(mvb[m]);const __m512i OWa=_mm512_broadcast_i64x2(_mm_setr_epi8(1,3,9,27,1,3,9,0,1,3,9,27,1,3,9,0)),OWb=_mm512_broadcast_i64x2(_mm_setr_epi16(1,1,81,81,1,1,81,81));__m128i Pk=_mm_load_si128((__m128i*)pick);__m128i W1=_mm_setr_epi8(1,3,9,27,1,3,9,0,0,0,0,0,0,0,0,0),W2=_mm_setr_epi16(1,1,81,81,0,0,0,0);
  while(1){long bi=ix++;if(bi>=b1)break;if(dn.count(bi))continue;size_t c0=bi*64,cn=min<size_t>(64,cl.size()-c0);const u64 full=cn==64?~0ull:(1ull<<cn)-1;memset(B,0,SZ*8);double tb=now(),tw=0;
   vector<array<u8,64>> g0i(cn);int dmin=99;for(size_t i=0;i<cn;i++){u32 x=cl[c0+i];dmin=min<int>(dmin,ds[x]);array<u8,64> q;for(int s=0;s<64;s++)q[s]=s;/*q = g0^-1 where g0 = m1 m2.. found by walking home*/while(ds[x]){for(int m=0;m<16;m++)if((nb[x][m]>>24)==ds[x]-1u){array<u8,64> r=q;for(int s=0;s<36;s++)r[s]=G[m].inv[q[s]];/*g0 = m1*rest, g0^-1 = rest^-1 * m1^-1*/
        // accumulate g0 forward instead, invert at the end
        for(int s=0;s<36;s++)r[s]=q[G[m].a[s]];q=r;x=nb[x][m]&0xffffff;break;}}
      array<u8,64> iv;for(int s=0;s<64;s++)iv[s]=s;for(int s=0;s<36;s++)iv[q[s]]=s;for(int j=0;j<4;j++)assert(q[24+3*j]==cs[cl[c0+i]][j]);g0i[i]=iv;}
   u32 buf[32];int bn=0;u64 bit=0;
   auto leaf=[&](__m512i P){__m128i a=_mm_shuffle_epi8(_mm512_castsi512_si128(P),Pk);__m128i c=_mm512_castsi512_si128(_mm512_permutexvar_epi8(P,Vp)),t=_mm512_castsi512_si128(_mm512_permutexvar_epi8(P,Vt));(void)a;
     __m128i ph=_mm512_castsi512_si128(P);(void)ph;u64 z=_mm_cvtsi128_si64(c);u32 key=_pext_u64(z,0x0707070707070707ull);__m128i s=_mm_madd_epi16(_mm_maddubs_epi16(t,W1),W2);u32 o=_mm_cvtsi128_si32(s)+_mm_extract_epi32(s,1);
     u32 id=(u32)(LA[key&4095]+LB[key>>12])*NO+o;u32 old=buf[bn];if(old!=~0u)B[old]|=bit;buf[bn]=id;_mm_prefetch((const char*)&B[id],_MM_HINT_T0);bn=(bn+1)&31;};
   // the reference stickers 0,3,..,21 sit in bytes 0..7 of the running map, so one permute per turn suffices
   alignas(64) u8 sel[64];for(int s=0;s<64;s++)sel[s]=s<8?3*s:s;(void)sel;
   __m512i Sel=_mm512_load_si512(sel);
   auto dfs=[&](auto&&self,__m512i P,u32 x,int rem,int last)->void{const auto&r=nb[x];for(int m=0;m<16;m++){u32 y=r[m];if((int)(y>>24)>rem-1)continue;int f=G[m].f;if(f==last||(f==2&&last==3))continue;if(rem==1&&f<2)continue;__m512i Q=_mm512_permutexvar_epi8(MV[m],P);
       if(rem==1)leaf(_mm512_permutexvar_epi8(Sel,Q));else{_mm_prefetch((const char*)&nb[y&0xffffff],_MM_HINT_T0);self(self,Q,y&0xffffff,rem-1,f);}}};
   u64*cur=nullptr;const __m512i M8=_mm512_set1_epi16(0x0801),M64=_mm512_set1_epi32(0x00400001),OFF=_mm512_set1_epi64(0x0000100000000000ll);
   auto block=[&](__m512i P,const array<u8,8>*w,u32 n,auto put){for(u32 i=0;i<n;i+=8){__m512i q=_mm512_permutexvar_epi8(_mm512_loadu_si512(w+i),P);__m512i c=_mm512_permutexvar_epi8(q,Vp),t=_mm512_permutexvar_epi8(q,Vt);
      __m512i k=_mm512_add_epi32(_mm512_madd_epi16(_mm512_maddubs_epi16(c,M8),M64),OFF);__m512i o=_mm512_madd_epi16(_mm512_maddubs_epi16(t,OWa),OWb);__m512i z=_mm512_add_epi32(_mm512_i32gather_epi32(k,TAB,4),o);z=_mm512_add_epi32(z,_mm512_srli_epi64(z,32));alignas(32) u32 id[8];_mm256_store_si256((__m256i*)id,_mm512_cvtepi64_epi32(z));u32 e=min<u32>(8,n-i);for(u32 j=0;j<e;j++)put(id[j]);}};
   auto words=[&](auto&&self,__m512i P,u32 x,int rem,int last,auto put)->void{if(rem<=LS){/*face repeats across the join are harmless: still words of this length*/u32 a=SI[rem][x],b=SI[rem][x+1];if(b>a)block(P,&SW[rem][a],b-a,put);return;}
     const auto&r=nb[x];for(int m=0;m<16;m++){u32 y=r[m];if((int)(y>>24)>rem-1)continue;int f=G[m].f;if(f==last||(f==2&&last==3))continue;self(self,_mm512_permutexvar_epi8(MV[m],P),y&0xffffff,rem-1,f,put);}};
   u64 cnt[40]={};bool any=false;
   for(int d=0;d<=n;d++){
    if(d&&any){for(int q=0;q<NP;q++){const u64*b=B+(size_t)q*NO;u64*o=N+(size_t)q*NO;const u64*s[8];for(int m=0;m<8;m++)s[m]=B+(size_t)PM[m][q]*NO;__m512i F=_mm512_set1_epi64(full);
       for(int e=0;e<NO;e+=8){__mmask8 k=e+8<=NO?255:(1<<(NO-e))-1;__m512i v=_mm512_maskz_loadu_epi64(k,b+e);if(_mm512_mask_cmpneq_epi64_mask(k,v,F))for(int m=0;m<8;m++)v=_mm512_or_si512(v,_mm512_mask_i32gather_epi64(_mm512_setzero_si512(),k,_mm256_loadu_si256((__m256i*)(OM[m]+e)),s[m],8));_mm512_mask_storeu_epi64(o+e,k,v);}}
      swap(B,N);}
    if(d<=p&&d>=10){ // longest words: one coset at a time into a small bitmap, then transpose 64 bitmaps into B
     double tq=now();const size_t W=(SZ+63)/64;u64*C=N;memset(C,0,W*64*8);
     for(size_t i=0;i<cn;i++){u32 x=cl[c0+i];if(ds[x]>d)continue;cur=C+i*W;u64*cc=cur;static thread_local vector<u32> bk(85*2048);u32*bp=bk.data();u32 fillc[85]={};auto fl=[&](u32 q){const u32*w=bp+q*2048;for(u32 h=0;h<fillc[q];h++){u32 z=w[h];cc[z>>6]|=1ull<<(z&63);}fillc[q]=0;};
      words(words,_mm512_loadu_si512(g0i[i].data()),x,d,9,[&](u32 z){u32 q=z>>19;bp[q*2048+fillc[q]]=z;if(++fillc[q]==2048)fl(q);});for(u32 q=0;q<85;q++)fl(q);}
     for(size_t w=0;w<W;w++){u64 a[64];for(int i=0;i<64;i++)a[i]=C[i*W+w];for(int j=32,q=0;j;j>>=1){u64 m=j==32?0xffffffffull:j==16?0x0000ffff0000ffffull:j==8?0x00ff00ff00ff00ffull:j==4?0x0f0f0f0f0f0f0f0full:j==2?0x3333333333333333ull:0x5555555555555555ull;for(int k=0;k<64;k=((k|j)+1)&~j){u64 t=((a[k]>>j)^a[k|j])&m;a[k|j]^=t;a[k]^=t<<j;}}
       size_t e=min<size_t>(64,SZ-w*64);for(size_t k=0;k<e;k++)B[w*64+k]|=a[k];}
     any=true;tw+=now()-tq;}
    else if(d<=p)for(size_t i=0;i<cn;i++){u32 x=cl[c0+i];if(ds[x]>d)continue;u64 bit=1ull<<i;__m512i P=_mm512_loadu_si512(g0i[i].data());if(d==0){array<u8,8> w[8];for(auto&q:w)for(int c=0;c<8;c++)q[c]=3*c;block(P,w,1,[&](u32 z){B[z]|=bit;});}else words(words,P,x,d,9,[&](u32 z){B[z]|=bit;});any=true;}
    u64 l=0;if(d<=5||d>=12){for(int q=0;q<NP;q++)for(int e=0;e<NO;e++)l+=__builtin_popcountll(full&~B[(size_t)q*NO+e]);cnt[d]=l;if(!l)break;}
   }
   vector<array<u32,2>> lf;u64 wl[40]={};if(cnt[n]&&cnt[n]<50000000)for(size_t z=0;z<SZ;z++){u64 v=full&~B[z];while(v){int i=__builtin_ctzll(v);v&=v-1;lf.push_back({cl[c0+i],(u32)z});}}
   lock_guard<mutex> l(mu);fwrite(lf.data(),8,lf.size(),fo);fflush(fo);fsync(fileno(fo));keep+=lf.size()*8;leftT+=lf.size();fprintf(fl,"batch %ld end %ld cosets %zu left",bi,keep,cn);for(int d=0;d<=n;d++)if(d<=5||d>=12)fprintf(fl," %d:%lu",d,cnt[d]);fprintf(fl," words %.1f sec %.1f\n",tw,now()-tb);fflush(fl);fsync(fileno(fl));
   for(int d=0;d<=n;d++)un[d]+=cnt[d];
  }};
 vector<thread> th;for(int i=0;i<TH;i++)th.emplace_back(work);for(auto&t:th)t.join();printf("wall %.0f s, leftovers %lu\n",now()-t0,leftT);for(auto&q:un)if(q.first<=5||q.first>=12)printf(" >%d: %lu\n",q.first,q.second);}
