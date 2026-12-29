// Direct solver for the stage two leftovers: s = b after a, |a|<=10 from a complete list, |b|<=11. Prints words.
#define LIB
#include "b.cpp"
typedef vector<u64> V;V T[11];
// 12 labels in 62 bits: ten flags and the twist of the eleventh; parity and twist sum fix the rest
u64 pack(const u8*f){u64 x=0;for(int i=0;i<10;i++)x|=(u64)f[i]<<(6*i);return x|(u64)(f[10]%3)<<60;}
void unpack(u64 x,u8*f){unsigned M=4095;int s=0;for(int i=0;i<10;i++){f[i]=x>>(6*i)&63;M&=~(1u<<f[i]/3);s+=f[i]%3;}int a=__builtin_ctz(M),b=31-__builtin_clz(M),o=x>>60;
  f[10]=3*a+o;f[11]=3*b+(36-s-o)%3;int e=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)e^=f[i]/3>f[j]/3;if(e){f[10]=3*b+o;f[11]=3*a+(36-s-o)%3;}}
u64 mvp(u64 x,const u8*p){u8 f[12];unpack(x,f);for(int i=0;i<11;i++)f[i]=p[f[i]];return pack(f);}
bool has(const V&v,u64 x){return binary_search(v.begin(),v.end(),x);}
int main(int c,char**v){initB();int h=atoi(v[2]);u8 id[12];for(int i=0;i<12;i++)id[i]=3*i;T[0]={pack(id)};
  for(int d=1;d<=h;d++){V n(T[d-1].size()*8);
    #pragma omp parallel for
    for(size_t i=0;i<T[d-1].size();i++)for(int m=0;m<8;m++)n[i*8+m]=mvp(T[d-1][i],BMV[m]);
    sort(n.begin(),n.end());n.erase(unique(n.begin(),n.end()),n.end());for(u64 x:n)if(!has(T[d-1],x)&&(d<2||!has(T[d-2],x)))T[d].push_back(x);fprintf(stderr,"T%d %zu\n",d,T[d].size());}
  u64 tot=0;for(int d=0;d<=h;d++)tot+=T[d].size();int lg=65-__builtin_clzll(tot);V hs(1ull<<lg,0);u64 mk=(1ull<<lg)-1;auto hh=[&](u64 x){return x*0x9E3779B97F4A7C15ull>>(64-lg);};
  for(int d=0;d<=h;d++)for(u64 x:T[d]){u64 k=hh(x);while(hs[k])k=(k+1)&mk;hs[k]=x;}
  auto look=[&](u64 x){u64 k=hh(x);while(hs[k]){if(hs[k]==x)return true;k=(k+1)&mk;}return false;};
  auto word=[&](u64 x){string w;int d=0;while(d<=h&&!has(T[d],x))d++;for(;d>0;d--){int m=0;for(;m<8;m++){u64 y=mvp(x,I[m]);if(has(T[d-1],y)){x=y;break;}}if(m==8)abort();w=char('0'+m)+w;}return w;};
  vector<St> sts;auto O=orbits();set<array<u64,3>>in;{ifstream f(v[1]);string t;u64 i,p,j;while(f>>t>>i>>p>>j)in.insert({i,p,j});}
  for(auto&[i,p,j]:in){auto o=O[i];int lb[10],n=0;for(int l=0;l<12;l++)if(l!=o.x&&l!=o.y)lb[n++]=l;int q=0,a[12];for(int l=0;l<12;l++)a[l]=l==o.x?10:l==o.y?11:q++;P=0;for(int x=0;x<12;x++)for(int y=x+1;y<12;y++)P^=a[x]>a[y];Sg=(6-o.fx%3-o.fy%3)%3;
    int dg[6];u64 x=p;for(int k=5;k>=0;k--){int m=30-3*k;dg[k]=x%m;x/=m;}int r[10]={0},t[10];for(int k=0;k<6;k++)r[k]=dg[k]/3,t[k]=dg[k]%3;r[6]=j/81;r[7]=j/27%3;t[6]=j/9%3;t[7]=j/3%3;t[8]=j%3;int e=P;for(int k=0;k<8;k++)e^=r[k]&1;r[8]=e;int s=Sg+30;for(int k=0;k<9;k++)s-=t[k];t[9]=s%3;
    u8 g[16]={0};unsigned M=1023;for(int k=0;k<10;k++){int z=_tzcnt_u32(_pdep_u32(1u<<r[k],M));M&=~(1u<<z);g[lb[k]]=3*z+t[k];}g[o.x]=o.fx;g[o.y]=o.fy;
    // positional check: the packed index must come back
    u8 od[16];memset(od,0x80,16);for(int k=0;k<10;k++)od[k]=lb[k];u64 by;int bt;index(_mm_loadu_si128((St*)g),_mm_loadu_si128((St*)od),by,bt);if(by!=p*41+j/8||bt!=(int)(j%8))abort();sts.push_back(_mm_loadu_si128((St*)g));}
  fprintf(stderr,"%zu states\n",sts.size());u64 un=0;map<int,u64>hist;const V&B=T[h];
  #pragma omp parallel for schedule(dynamic,4) reduction(+:un)
  for(size_t q=0;q<sts.size();q++){const u8*g=(u8*)&sts[q];bool ok=false;
    for(u64 k=0;k<B.size()*9&&!ok;k++){u8 f[12],a[12],G[36];u64 x=B[(k%B.size())*1000003%B.size()];int m=k/B.size();if(m)x=mvp(x,BMV[m-1]);unpack(x,f);
      for(int l=0;l<12;l++)for(int o=0;o<3;o++)G[3*l+o]=sh(f[l],o);for(int l=0;l<12;l++)a[l]=G[g[l]];u64 y=pack(a);if(!look(y))continue;
      // c g = a, so g = c^-1 a: apply a's word, then c's word backwards and inverted (move i^1 undoes move i)
      string w=word(y),cw;if(m){u64 z=B[(k%B.size())*1000003%B.size()];cw=word(z)+char('0'+m-1);}else cw=word(x);reverse(cw.begin(),cw.end());for(char&ch:cw)ch=((ch-'0')^1)+'0';w+=cw;ok=true;
      #pragma omp critical
      {for(int l=0;l<12;l++)printf("%d ",g[l]);printf("%s\n",w.c_str());hist[w.size()]++;}}
    un+=!ok;}
  fprintf(stderr,"unsolved %llu\n",(unsigned long long)un);for(auto&p:hist)fprintf(stderr,"solution length %d: %llu\n",p.first,(unsigned long long)p.second);}
