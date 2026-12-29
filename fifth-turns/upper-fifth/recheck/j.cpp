// Best of 30 face pairs: take every placement that needs 14 (full set, all symmetry images) and search for a whole
// position all of whose 30 views lie in that set.  ./j N : plant N random positions first, as a control.
#define LIB
#include "a.cpp"
typedef array<u8,8> Row; vector<Row> R;
u64 pk(const Row&r){u64 x;memcpy(&x,r.data(),8);return x;}
int O[6],rc[60][8]; // rc[r][l]: label flag met by view r at standard label l
int main(int c,char**v){init();int plant=c>1?atoi(v[1]):0;
  for(int y:ys){u8*p=mp(fn(1,y),0);vector<Row>q;
    forG(y,[&](u64 g,const int*A,uint32_t Mt){const u8*o=p+g*210;int r=0;for(int s=0;s<20;s++)if(Mt>>s&1)for(int k=0;k<3;k++,r++){u64 w=FULL&~ld(o+5*r);if(!w)continue;
      w=_pdep_u64(w,m60(Mt&~(1u<<s)));while(w){int z=__builtin_ctzll(w);w&=w-1;Row a={(u8)H,(u8)y,(u8)A[0],(u8)A[1],(u8)A[2],(u8)A[3],(u8)(3*s+k),(u8)z};
        #pragma omp critical
        q.push_back(a);}}});
    munmap(p,SZ);set<int>im;for(int i=0;i<4;i++){Tr t=mk(i,y);if(!im.insert(t.y2).second)continue;u8 iq[8][60];for(int l=0;l<8;l++)for(int z=0;z<60;z++)iq[l][t.q[l][z]]=z;
      for(auto&a:q){Row b;for(int l=0;l<8;l++)b[l]=iq[l][a[t.src[l]]];if(b[0]!=H||b[1]!=t.y2)abort();R.push_back(b);}}
    fprintf(stderr,"y%d %zu x%zu\n",y,q.size(),im.size());}
  printf("placements needing 14: %zu\n",R.size());
  for(int r=0;r<60;r++)for(int l=0;l<8;l++)rc[r][l]=ROT[r][3*L[l]];
  auto view=[&](const u8*g,int r){Row a;for(int l=0;l<8;l++){int f=rc[r][l];a[l]=sh(g[f/3],f%3);}const u8*t=rotTo(a[0],H);for(auto&x:a)x=t[x];return a;};
  mt19937 rng(7);set<vector<u8>>pl;
  for(int i=0;i<plant;i++){vector<u8>g(20);vector<int>p(20);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);for(int k=0;k<20;k++)g[k]=3*p[k]+rng()%3;
    const u8*t=rotTo(g[L[0]],H);for(auto&x:g)x=t[x];pl.insert(g);for(int r=0;r<60;r++)R.push_back(view(g.data(),r));}
  sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());vector<u64>hs(1u<<27,0);auto hh=[](u64 x){return (x*0x9E3779B97F4A7C15ull)>>37;};
  for(auto&a:R){u64 x=pk(a),h=hh(x);while(hs[h])h=(h+1)&((1u<<27)-1);hs[h]=x;}
  auto in=[&](const Row&a){u64 x=pk(a),h=hh(x);while(hs[h]){if(hs[h]==x)return true;h=(h+1)&((1u<<27)-1);}return false;};
  // symmetry check of the set: the half turn swapping the two faces must map it to itself
  u64 bad=0,selfr=0;for(int r=0;r<60;r++){set<int>s;for(int l=0;l<8;l++)s.insert(rc[r][l]/3);set<int>s0(L,L+8);if(s==s0&&rc[r][0]!=H){selfr++;
    for(auto&a:R){u8 g[20];for(int l=0;l<8;l++)g[L[l]]=a[l];bad+=!in(view(g,r));}}}
  printf("half turn check: %llu rotation, %llu misses\n",(unsigned long long)selfr,(unsigned long long)bad);
  // overlap of six
  int no=0;for(int r=0;r<60&&no!=6;r++){no=0;for(int l=0;l<8;l++){bool q=false;for(int k=0;k<8;k++)q|=rc[r][l]/3==L[k];if(q){if(no<6)O[no]=l;no++;}}}if(no!=6)abort();
  auto key=[&](const int*f){const u8*t=rotTo(f[0],H);u64 k=0;for(int i=1;i<6;i++)k=k*60+t[f[i]];return k;};
  vector<pair<uint32_t,uint32_t>>ix(R.size()); // key fits in 30 bits
  for(size_t i=0;i<R.size();i++){int f[6];for(int j=0;j<6;j++)f[j]=R[i][O[j]];ix[i]={(uint32_t)key(f),(uint32_t)i};}sort(ix.begin(),ix.end());
  u64 lev[21]={0};vector<vector<u8>>found;
  #pragma omp parallel for schedule(dynamic,1024) reduction(+:lev[:21])
  for(size_t i=0;i<R.size();i++){u8 g[20];memset(g,255,20);for(int l=0;l<8;l++)g[L[l]]=R[i][l];
    auto rec=[&](auto&&self,uint32_t D)->void{int n=__builtin_popcount(D);
      for(int r=0;r<60;r++){bool all=true;for(int l=0;l<8;l++)all&=D>>(rc[r][l]/3)&1;if(all&&!in(view(g,r)))return;}
      lev[n]++;if(n==20){
        #pragma omp critical
        found.push_back(vector<u8>(g,g+20));return;}
      int br=-1;size_t bs=~0ull;pair<size_t,size_t>rg;
      for(int r=0;r<60;r++){bool all=true;for(int l=0;l<8;l++)all&=D>>(rc[r][l]/3)&1;if(all)continue;bool ok=true;int f[6];for(int j=0;j<6&&ok;j++){int z=rc[r][O[j]];if(!(D>>(z/3)&1))ok=false;else f[j]=sh(g[z/3],z%3);}if(!ok)continue;
        uint32_t k=key(f);size_t a=lower_bound(ix.begin(),ix.end(),make_pair(k,0u))-ix.begin(),b=a;while(b<ix.size()&&ix[b].first==k)b++;if(b-a<bs){bs=b-a;br=r;rg={a,b};}}
      if(br<0)abort();
      uint32_t used=0;for(int k=0;k<20;k++)if(D>>k&1)used|=1u<<(g[k]/3);
      for(size_t e=rg.first;e<rg.second;e++){const Row&a=R[ix[e].second];int z0=rc[br][O[0]];const u8*t=rotTo(a[O[0]],sh(g[z0/3],z0%3));
        uint32_t D2=D,u2=used;bool ok=true;int un[8],nu=0;for(int l=0;l<8&&ok;l++){int z=rc[br][l],w=sh(t[a[l]],(3-z%3)%3),k=z/3;if(D2>>k&1)ok=g[k]==w;else if(u2>>(w/3)&1)ok=false;else{g[k]=w;D2|=1u<<k;u2|=1u<<(w/3);un[nu++]=k;}}
        if(ok)self(self,D2);while(nu)g[un[--nu]]=255;}};
    uint32_t D=0;for(int l=0;l<8;l++)D|=1u<<L[l];rec(rec,D);}
  for(int n=8;n<=20;n++)printf("partial positions with %d corners still possible: %llu\n",n,(unsigned long long)lev[n]);
  sort(found.begin(),found.end());found.erase(unique(found.begin(),found.end()),found.end());size_t hit=0;for(auto&g:found)hit+=pl.count(g);
  printf("whole positions with all 30 views in the set: %zu; planted %zu, planted found %zu\n",found.size(),pl.size(),hit);}
