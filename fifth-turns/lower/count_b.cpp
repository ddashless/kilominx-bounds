// Independent check: automaton on descent sets. t[K] = words (cost d) in which every face of clique K can be moved last.
// Own corner model: 20 corners as face triples, cyclic order from cross products, state = (corner, twist) per piece, no rotation tables,
// held piece handled by explicit recolouring. Residues mod two 31-bit primes. usage: ind metric D c1 c2 ..  (corner 0 held)
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64; typedef array<double,3> V;
double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];} V cr(V a,V b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
int main(int c,char**v){double p=(1+sqrt(5))/2;vector<V>f;for(int s:{1,-1})for(int t:{1,-1}){f.push_back({t*p,0.,(double)s});f.push_back({(double)s,t*p,0.});f.push_back({0.,(double)s,t*p});}
 // corner states as ordered anticlockwise triples of faces: 60
 vector<array<int,3>>st;map<array<int,3>,int>id;auto nb=[&](int a,int b){return a!=b&&dot(f[a],f[b])>0;};
 for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int d=0;d<12;d++)if(nb(a,b)&&nb(b,d)&&nb(a,d)&&dot(cr(f[a],f[b]),f[d])>0){id[{a,b,d}]=st.size();st.push_back({a,b,d});}
 assert(st.size()==60);
 // face turn as permutation of the 12 face directions
 int tp[12][12];for(int a=0;a<12;a++)for(int b=0;b<12;b++){if(a==b||!nb(a,b)){tp[a][b]=-1;if(a==b)tp[a][b]=a;continue;}for(int d=0;d<12;d++)if(nb(a,d)&&nb(b,d)&&dot(cr(f[a],f[b]),f[d])>0)tp[a][b]=d;}
 for(int a=0;a<12;a++)for(int b=0;b<12;b++)if(tp[a][b]<0){int q=-1,qq=-1;for(int x=0;x<12;x++)if(dot(f[x],f[b])<-1.5*0-p*p)q=x;/*antipode*/ if(q==a){tp[a][b]=b;continue;}qq=tp[a][q];for(int x=0;x<12;x++)if(dot(f[x],f[qq])<-p*p)tp[a][b]=x;}
 int met=atoi(v[1]),D=atoi(v[2]),k=c-3;
 // mv[a][i][s], and frame normaliser: face permutation taking held corner back to state 0
 static int mv[12][5][60];static int fp[12][5][12];
 for(int a=0;a<12;a++)for(int i=0;i<5;i++){int e[12];for(int b=0;b<12;b++){e[b]=b;for(int j=0;j<i;j++)e[b]=tp[a][e[b]];}
  auto im=[&](int s){auto t=st[s];if(t[0]!=a&&t[1]!=a&&t[2]!=a)return s;return id.at({e[t[0]],e[t[1]],e[t[2]]});};
  auto h=st[im(0)];int back[12];if(im(0)==0)for(int b=0;b<12;b++)back[b]=b;else{int inv[12];for(int b=0;b<12;b++)inv[e[b]]=b;for(int b=0;b<12;b++)back[b]=inv[b];}
  assert((id.at({back[h[0]],back[h[1]],back[h[2]]})==0));
  for(int s=0;s<60;s++){auto t=st[im(s)];mv[a][i][s]=id.at({back[t[0]],back[t[1]],back[t[2]]});}for(int b=0;b<12;b++)fp[a][i][b]=back[b];}
 vector<int>cl;map<int,int>ci;for(int K=0;K<4096;K++){bool ok=1;for(int a=0;a<12;a++)for(int b=0;b<a;b++)if(K>>a&1&&K>>b&1&&nb(a,b))ok=0;if(ok){ci[K]=cl.size();cl.push_back(K);}}
 int nc=cl.size();printf("cliques %d\n",nc);
 // compact index: distinct corners, 57*54*..; corner number = st index/.. via own numbering
 int cn[60],tw[60];{map<array<int,3>,int>q;for(int s=0;s<60;s++){auto t=st[s];int m=min_element(t.begin(),t.end())-t.begin();array<int,3>r={t[m],t[(m+1)%3],t[(m+2)%3]};if(!q.count(r))q[r]=q.size()-0;cn[s]=q[r];tw[s]=m;}}
 int c0=cn[0];size_t n=1;for(int i=0;i<k;i++)n*=3*(19-i);
 auto enc=[&](const int*y){size_t r=0;u32 used=1u<<c0;for(int j=0;j<k;j++){int q=cn[y[j]];r=r*(3*(19-j))+3*(q-__builtin_popcount(used&((1u<<q)-1)))+tw[y[j]];used|=1u<<q;}return r;};
 int s_of[20][3];for(int s=0;s<60;s++)s_of[cn[s]][tw[s]]=s;
 auto dec=[&](size_t r,int*y){int dg[8];for(int j=k-1;j>=0;j--){dg[j]=r%(3*(19-j));r/=3*(19-j);}u32 used=1u<<c0;for(int j=0;j<k;j++){int q=dg[j]/3;int x=0;for(;;x++)if(!(used>>x&1)&&q--==0)break;used|=1u<<x;y[j]=s_of[x][dg[j]%3];}};
 const u64 P=atoll(getenv("PR")?getenv("PR"):"2147483647");
 int y0[8];{vector<int>o;for(int q=0;q<20;q++)if(q!=c0)o.push_back(q);for(int i=0;i<k;i++)y0[i]=s_of[o[atoi(v[3+i])-1]][0];}
 if(getenv("FACE")){int a=st[0][0],i=0;for(int q=0;q<20&&i<k;q++)if(q!=c0){auto r=st[s_of[q][0]];if(r[0]==a||r[1]==a||r[2]==a)y0[i++]=s_of[q][0];}assert(i==k);}
 vector<vector<vector<u32>>>t(3,vector<vector<u32>>(nc,vector<u32>(n,0)));vector<u32>cum(n,0);
 t[0][0][enc(y0)]=1;cum[enc(y0)]=1;u64 tot=1;
 // held frame rotates with the move, so clique labels are carried through fp
 for(int d=1;d<=D;d++){auto&W=t[d%3];
  // t_K(d) = sum_i [ t'_{K\f} - t'_K ](d-cost i) after undoing f^i ; f = lowest face of K
  #pragma omp parallel for schedule(dynamic,2048)
  for(size_t x=0;x<n;x++){int y[8];dec(x,y);
   u32 al[12][5]={};size_t jx[12][5];for(int a=0;a<12;a++)for(int i=1;i<5;i++){int q[8];for(int j=0;j<k;j++)q[j]=mv[a][i][y[j]];jx[a][i]=enc(q);}
   u64 s=0;for(int q=1;q<nc;q++){int K=cl[q],a=__builtin_ctz(K);u64 w=0;
    for(int i=1;i<5;i++){int co=met&&(i==2||i==3)?2:1;if(d<co)continue;int A=0;for(int b=0;b<12;b++)if(K>>b&1)A|=1<<fp[a][i][b];int B=A&~(1<<fp[a][i][a]);auto&O=t[(d-co)%3];w+=O[ci.find(B)->second][jx[a][i]]+P-O[ci.find(A)->second][jx[a][i]];}
    W[q][x]=w%P;s+=__builtin_popcount(K)&1?W[q][x]:P-W[q][x];}
   W[0][x]=s%P;cum[x]=(cum[x]+W[0][x])%P;}
  u64 T=0;for(size_t x=0;x<n;x++)T=(T+W[0][x])%P;tot=(tot+T)%P;if(d<5||d==D)printf("d %d layer mod P %llu cum mod P %llu\n",d,(unsigned long long)T,(unsigned long long)tot),fflush(stdout);}
 // multiset fingerprint of cum: sorted residues hash, and residues list
 vector<u32>z=cum;sort(z.begin(),z.end());u64 h=1469598103934665603ull;for(u32 q:z)h=(h^q)*1099511628211ull;printf("sorted-residue hash %016llx\n",(unsigned long long)h);
 if(getenv("FIND")){u64 w=atoll(getenv("FIND"));size_t m=0;for(u32 q:cum)m+=q==w;printf("states with residue %llu: %zu\n",(unsigned long long)w,m);}
}
