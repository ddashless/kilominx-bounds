// Stage B with a bigger subgroup: K = 4 faces on 12 corners, H = <U,L,F> on 10 corners (35,712,835,200 positions).
// One coset of H at a time, one bit per position. Words are listed to length p; after that the coset is extended by H's own turns.
// Twists are indexed by corner piece, so appending a turn is a translation of the twist vector inside a row.
// usage: [FTM=1] c3 n p first last threads out   (n target, cosets first..last-1, resumes from out.log)
// out: records of 4 u32 {coset key, row, twist index, level} for levels where at most CAP positions are left
#include "../geo.h"
#include <sys/mman.h>
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int ac,char**av){int n=atoi(av[1]),p=atoi(av[2]),i0=atoi(av[3]),i1=atoi(av[4]),T=atoi(av[5]);string out=av[6];
 bool FTM=getenv("FTM");auto ev=[](const char*s,long d){return getenv(s)?atol(getenv(s)):d;};const int SL=ev("SL",FTM?4:6),NC=ev("NC",FTM?9:13);const u64 CAP=ev("CAP",1000000);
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
 auto rank=[&](__m128i pos){return T1[_pext_u64(_mm_cvtsi128_si64(pos),M20)]*60u+T2[_pext_u64(_mm_cvtsi128_si64(_mm_srli_si128(pos,5)),M20)];};
 // H's single turns: for a destination row, the source row and the twist added on the way
 struct G{alignas(16) u8 ip[16],tw[16];};vector<G> gen;for(int m:g1)if(isH[m]){G q{};for(int x=0;x<10;x++){int l=mv[m].p[3*x];q.ip[l/3]=x;q.tw[x]=l%3;}gen.push_back(q);}
 static int ix27[27][32];for(int d=0;d<27;d++)for(int w=0;w<32;w++){int r=0,q=1,a=w,b=d;for(int i=0;i<3;i++){r+=((a%3-b%3+3)%3)*q;q*=3;a/=3;b/=3;}ix27[d][w]=w<27?r:31;}
 struct Tr{u32 mA,mB;int sA,sB;};static Tr tr[3][3];{int st[3]={1,3,9};for(int d=0;d<3;d++)for(int a=0;a<3;a++){Tr t{0,0,a*st[d],(3-a)%3*st[d]};for(int b=0;b<27;b++){if(b/st[d]%3+a<3)t.mA|=1u<<b;else t.mB|=1u<<b;}tr[d][a]=t;}}
 const u32 M27=(1u<<27)-1;
 alignas(64) u8 tp[64]={},tt[64]={};for(int s=0;s<36;s++)tp[s]=s/3,tt[s]=s%3;__m512i Tp=_mm512_load_si512(tp),Tt=_mm512_load_si512(tt);
 const __m128i Ord=_mm_setr_epi8(0,1,2,-1,3,4,5,-1,6,7,8,-1,-1,-1,-1,-1),W139=_mm_setr_epi8(1,3,9,0,1,3,9,0,1,3,9,0,0,0,0,0),One=_mm_set1_epi16(1);
 auto dig=[&](__m128i t){return _mm_madd_epi16(_mm_maddubs_epi16(_mm_shuffle_epi8(t,Ord),W139),One);}; // three base-27 digits
 vector<__m512i> MV;for(auto&m:mv)MV.push_back(_mm512_load_si512(m.p));const int NM=mv.size();
 vector<vector<int>> nxt(17);u32 okm[17]={};for(int a=0;a<17;a++)for(int b=0;b<NM;b++){if(a<16){if(mv[a].face==mv[b].face)continue;if(gg.commute(a,b)&&mv[b].face<mv[a].face)continue;}nxt[a].push_back(b);okm[a]|=1u<<b;}
 struct Suf{alignas(64) u8 p[64];};vector<Suf> sl[4];vector<u32> so[4];vector<u8> sf[4];
 for(int z=0;z<4;z++){vector<tuple<u32,u8,Suf>> tmp;const int WL=SL-(z>>1);int cw=0;vector<int> w;auto rec=[&](auto&&self,int last)->void{if(cw==WL){if(!(z&1)&&isH[w.back()])return;Suf q;for(int i=0;i<64;i++){u8 v=i;if(i<60)for(int m:w)v=mv[m].p[v];q.p[i]=v;}int iv[60];for(int i=0;i<60;i++)iv[q.p[i]]=i;tmp.push_back({iv[30]*36+iv[33],(u8)w[0],q});return;}
    for(int m:nxt[last]){if(cw+wt[m]>WL)continue;w.push_back(m);cw+=wt[m];self(self,m);cw-=wt[m];w.pop_back();}};rec(rec,16);
  sort(tmp.begin(),tmp.end(),[](auto&a,auto&b){return get<0>(a)<get<0>(b);});so[z].assign(36*36+1,0);for(auto&t:tmp){so[z][get<0>(t)+1]++;sf[z].push_back(get<1>(t));sl[z].push_back(get<2>(t));}for(size_t i=1;i<so[z].size();i++)so[z][i]+=so[z][i-1];}
 // DUMP=file LV=level K=count: print moves and K random records of that level as full permutations, for conv5.py and mitm5
 if(const char*f=getenv("DUMP")){for(size_t m=0;m<mv.size();m++){printf("M %d %d",mv[m].face,mv[m].pw);for(int i=0;i<36;i++)printf(" %d",mv[m].p[i]);puts("");}
  FILE*q=fopen(f,"rb");assert(q);vector<array<u32,4>> v;array<u32,4> r;const u32 lv=ev("LV",19);while(fread(&r,16,1,q)==1)if(r[3]==lv)v.push_back(r);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());mt19937_64 rg(ev("SEED",1));shuffle(v.begin(),v.end(),rg);size_t K=ev("K",1000);if(v.size()>K)v.resize(K);
  for(auto&x:v){int t[2]={(int)x[0]/36,(int)x[0]%36},d=d1[x[0]];u8 st[36],W[36];for(int i=0;i<36;i++)st[i]=i;vector<int> w;while(d)for(int m:g1){int a=mv[m].p[t[0]],b=mv[m].p[t[1]];if(d1[a*36+b]==d-1){t[0]=a;t[1]=b;w.push_back(m);d--;break;}}
   for(int s=0;s<36;s++){u8 z=s;for(int m:w)z=mv[m].p[z];st[z]=s;}int e=x[2],sm=0;for(int c=0;c<12;c++){int pos=c<10?pm[x[1]][c]:c,tw=0;if(c<9){tw=e%3;e/=3;sm+=tw;}else if(c==9)tw=(30-sm)%3;for(int j=0;j<3;j++)W[st[3*c+j]]=3*pos+(j+tw)%3;}
   printf("E");for(int i=0;i<36;i++)printf(" %d",W[i]);puts("");}
  return 0;}
 size_t bytes=(size_t)NR*RW*4+4096;auto al=[&]{void*q=mmap(0,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);assert(q!=MAP_FAILED);madvise(q,bytes,MADV_HUGEPAGE);return (u32*)q;};u32*B=al(),*N=al();
 set<u32> have;{ifstream f(out+".log");string l;while(getline(f,l)){istringstream s(l);string a;u32 c;s>>a>>c;if(a=="coset")have.insert(c);}}FILE*fl=fopen((out+".log").c_str(),"a"),*fo=fopen(out.c_str(),"ab");
 auto par=[&](auto fn){vector<thread> th;for(int t=0;t<T;t++)th.emplace_back(fn,t);for(auto&x:th)x.join();};
 printf("cosets %zu, moves %d, H turns %zu\n",cs.size(),NM,gen.size());fflush(stdout);
 for(int ci=i0;ci<min(i1,(int)cs.size());ci++){u32 X=cs[ci];if(have.count(X))continue;double t0=now(),tw=0,tc=0;par([&](int t){size_t a=bytes/4*t/T,b=bytes/4*(t+1)/T;memset(B+a,0,(b-a)*4);});
  alignas(64) u8 st[64]={};{int t[2]={(int)X/36,(int)X%36};vector<int> w;int d=d1[X];while(d)for(int m:g1){int a=mv[m].p[t[0]],b=mv[m].p[t[1]];if(d1[a*36+b]==d-1){t[0]=a;t[1]=b;w.push_back(m);d--;break;}}
   u8 wp[36];for(int s=0;s<36;s++){u8 v=s;for(int m:w)v=mv[m].p[v];wp[v]=s;}for(int k=0;k<12;k++)st[k]=wp[3*k];}
  const __m512i S0=_mm512_load_si512(st);string line="coset "+to_string(X)+" "+to_string(ci);
  for(int len=0;len<=n;len++){double a0=now();const int zz=len<=NC;
   if(len>NC){const u32 CH=600;atomic<u32> nx{0};par([&](int){while(1){u32 a=nx.fetch_add(CH);if(a>=NR)break;for(u32 r=a;r<a+CH;r++){const u32*own=B+(size_t)r*RW;u32*d=N+(size_t)r*RW;
        bool full=true;for(int w=0;w<RW&&full;w+=27)for(int q=0;q<27;q++)full&=own[w+q]==M27;
        if(full){memcpy(d,own,RW*4);continue;}
        __m128i P=_mm_loadu_si128((const __m128i*)pm[r].data());struct{const u32*s;u32 dg[4];}E[12];int ng=gen.size();
        for(int j=0;j<ng;j++){__m128i sp=_mm_shuffle_epi8(_mm_load_si128((const __m128i*)gen[j].ip),P);__m128i t=_mm_shuffle_epi8(_mm_load_si128((const __m128i*)gen[j].tw),sp);E[j].s=B+(size_t)rank(sp)*RW;_mm_storeu_si128((__m128i*)E[j].dg,dig(t));}
        __m512i ac[27][2];for(int b=0;b<27;b++){ac[b][0]=_mm512_loadu_si512(own+27*b);ac[b][1]=_mm512_maskz_loadu_epi32(0x7ff,own+27*b+16);}
        for(int j=0;j<ng;j++){const u32*s=E[j].s;const int*ob=ix27[E[j].dg[2]];__m512i i0=_mm512_loadu_si512(ix27[E[j].dg[1]]),i1=_mm512_loadu_si512(ix27[E[j].dg[1]]+16);int l=E[j].dg[0];const Tr*q[3]={&tr[0][l%3],&tr[1][l/3%3],&tr[2][l/9]};
          __m512i mA[3],mB[3];__m128i sA[3],sB[3];for(int k=0;k<3;k++)mA[k]=_mm512_set1_epi32(q[k]->mA),mB[k]=_mm512_set1_epi32(q[k]->mB),sA[k]=_mm_cvtsi32_si128(q[k]->sA),sB[k]=_mm_cvtsi32_si128(q[k]->sB);
          for(int b=0;b<27;b++){const u32*z=s+27*ob[b];__m512i x0=_mm512_loadu_si512(z),x1=_mm512_maskz_loadu_epi32(0x7ff,z+16);__m512i y0=_mm512_permutex2var_epi32(x0,i0,x1),y1=_mm512_permutex2var_epi32(x0,i1,x1);
            for(int k=0;k<3;k++){y0=_mm512_or_si512(_mm512_sll_epi32(_mm512_and_si512(y0,mA[k]),sA[k]),_mm512_srl_epi32(_mm512_and_si512(y0,mB[k]),sB[k]));y1=_mm512_or_si512(_mm512_sll_epi32(_mm512_and_si512(y1,mA[k]),sA[k]),_mm512_srl_epi32(_mm512_and_si512(y1,mB[k]),sB[k]));}
            ac[b][0]=_mm512_or_si512(ac[b][0],y0);ac[b][1]=_mm512_or_si512(ac[b][1],y1);}}
        for(int b=0;b<27;b++){_mm512_storeu_si512(d+27*b,ac[b][0]);_mm512_mask_storeu_epi32(d+27*b+16,0x7ff,ac[b][1]);}}}});
     swap(B,N);}
   double a1=now();tc+=a1-a0;
   if(len<=p){struct Tk{__m512i v;int rem,last;};vector<Tk> tk;
     // split the word tree into tasks two moves deep
     {if(len<=SL+4)tk.push_back({S0,len,16});else{vector<Tk> a{{S0,len,16}};for(int z=0;z<2;z++){vector<Tk> b;for(auto&k:a)for(int m:nxt[k.last])b.push_back({_mm512_permutexvar_epi8(k.v,MV[m]),k.rem-wt[m],m});a.swap(b);}tk.swap(a);}}
     atomic<size_t> nx{0};par([&](int){const int RB=128;u64 rb[RB];fill(rb,rb+RB,~0ull);int rp=0;
       auto set1=[&](u64 o){u32 b=1u<<(o&31);u32*q=B+(o>>5);if(!(*q&b))__atomic_fetch_or(q,b,__ATOMIC_RELAXED);};
       auto put=[&](__m512i q){__m128i pos=_mm512_castsi512_si128(_mm512_permutexvar_epi8(q,Tp)),t=dig(_mm512_castsi512_si128(_mm512_permutexvar_epi8(q,Tt)));u64 ad=((u64)rank(pos)*RW+_mm_extract_epi32(t,1)+27*_mm_extract_epi32(t,2))<<5|_mm_cvtsi128_si32(t);__builtin_prefetch(B+(ad>>5),1);u64 o=rb[rp];rb[rp]=ad;rp=(rp+1)%RB;if(o!=~0ull)set1(o);};
       auto key=[](__m512i q){u32 a=_mm_extract_epi16(_mm512_castsi512_si128(q),5);return (a&255)*36+(a>>8);};
       auto dfs=[&](auto&&self,__m512i v,int rem,int last)->void{if(d1[key(v)]>rem)return;if(rem==0){if(last==16||zz||!isH[last])put(v);return;}
         if(rem==SL||rem==SL-1){int y=zz+2*(rem!=SL);u32 z=key(v),ok=okm[last];const u8*f=sf[y].data();const Suf*s=sl[y].data();for(u32 i=so[y][z],e=so[y][z+1];i<e;i++)if(ok>>f[i]&1)put(_mm512_permutexvar_epi8(v,_mm512_load_si512(s[i].p)));return;}
         for(int m:nxt[last])if(wt[m]<=rem)self(self,_mm512_permutexvar_epi8(v,MV[m]),rem-wt[m],m);};
       while(1){size_t i=nx++;if(i>=tk.size())break;if(tk[i].rem>=0)dfs(dfs,tk[i].v,tk[i].rem,tk[i].last);}for(u64 o:rb)if(o!=~0ull)set1(o);});}
   tw+=now()-a1;
   if(len<NC)continue;
   atomic<u64> mk{0};par([&](int t){size_t a=(size_t)NR*RW*t/T,b=(size_t)NR*RW*(t+1)/T;u64 c=0;size_t i=a;for(;i+16<=b;i+=16)c+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(_mm512_loadu_si512(B+i)));for(;i<b;i++)c+=__builtin_popcount(B[i]);mk+=c;});
   u64 left=(u64)NR*19683-mk;line+=" "+to_string(len)+":"+to_string(left);
   if(getenv("V")){printf("len %d left %lu t=%.1f\n",len,left,now()-a0);fflush(stdout);}
   if(left&&left<=CAP&&len>=ev("DL",0))for(u32 r=0;r<NR;r++)for(int w=0;w<RW;w++){u32 u=M27&~B[(size_t)r*RW+w];while(u){int z=__builtin_ctz(u);u&=u-1;u32 e[4]={X,r,(u32)(27*w+z),(u32)len};fwrite(e,4,4,fo);}}
   if(!left)break;}
  fflush(fo);char b[99];snprintf(b,99," words %.0f closure %.0f total %.0f",tw,tc,now()-t0);fprintf(fl,"%s%s\n",line.c_str(),b);fflush(fl);printf("%s%s\n",line.c_str(),b);fflush(stdout);}
}
