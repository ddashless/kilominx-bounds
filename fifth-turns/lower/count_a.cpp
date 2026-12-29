// kilominx words per relative state of k+1 corners (corner 0 held). usage: k2 metric(0 FTM,1 5thTM) D c1 c2 ...
// -DT=double explore; -DEXACT: unsigned __int128, exact as long as the true counts are < 2^128
#include <bits/stdc++.h>
using namespace std;
#ifdef EXACT
typedef unsigned __int128 T; typedef __int128 I;
#elif defined(FL)
typedef float T; typedef double I;
#else
typedef double T; typedef double I;
#endif
string str(T a){
#ifdef EXACT
 string s;if(!a)return "0";while(a){s+=char('0'+(int)(a%10));a/=10;}reverse(s.begin(),s.end());return s;
#else
 char b[40];sprintf(b,"%.8g",(double)a);return b;
#endif
}
int mt[60][60],cor[60],R[12][5],in[12][20],ad[12][12],inv_[60],act[12][5][60],fr[60][12],m[12][5][60],nr[12][5];
typedef vector<I> Q;
Q mu(Q a,Q b){Q r(a.size()+b.size()-1);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];return r;}
int main(int c,char**v){ifstream g("geo.txt");for(auto&r:mt)for(int&x:r)g>>x;for(int&x:cor)g>>x;for(auto&r:R)for(int&x:r)g>>x;for(auto&r:in)for(int&x:r)g>>x;for(auto&r:ad)for(int&x:r)g>>x;
 for(int a=0;a<60;a++)for(int b=0;b<60;b++)if(!mt[a][b])inv_[a]=b;
 for(int f=0;f<12;f++)for(int i=0;i<5;i++)for(int s=0;s<60;s++)act[f][i][s]=in[f][cor[s]]?mt[R[f][i]][s]:s;
 for(int r=0;r<60;r++)for(int f=0;f<12;f++){int x=mt[mt[r][R[f][1]]][inv_[r]];fr[r][f]=-1;for(int h=0;h<12;h++)if(R[h][1]==x)fr[r][f]=h;assert(fr[r][f]>=0);}
 for(int f=0;f<12;f++)for(int i=0;i<5;i++){int r=inv_[act[f][i][0]];nr[f][i]=r;for(int s=0;s<60;s++)m[f][i][s]=mt[r][act[f][i][s]];}
 int met=atoi(v[1]),D=atoi(v[2]),k=c-3;size_t n=1;for(int i=0;i<k;i++)n*=60;
 size_t st=0,p60[8]={1};for(int i=1;i<8;i++)p60[i]=p60[i-1]*60;
 for(int i=0;i<k;i++){int q=atoi(v[3+i]);for(int s=0;s<60;s++)if(cor[s]==q){st+=p60[i]*s;break;}}
 Q dn=met?Q{1,2,0,-3,-2,2}:Q{1,3,-4},p0=met?Q{0,0,2,4,2,-2}:Q{0,0,4},p[2]={met?Q{0,-1,-2,-1}:Q{0,-1},met?Q{0,0,0,1}:Q{0}};
 int nt=met?2:1; Q d2=mu(dn,dn),d3=mu(d2,dn);const int L=16;
 // fields: 0 S;1,2 V;3..5 opp pairs by #type2;6..8 far pairs;9..12 triples
 vector<Q> co(13,Q(40));auto add=[&](int w,Q a,int q){for(size_t i=0;i<a.size();i++)co[w][i]+=a[i]*(I)q;};
 add(0,d3,1);add(0,mu(d2,p0),12);add(0,mu(dn,mu(p0,p0)),36);add(0,mu(p0,mu(p0,p0)),20);
 for(int a=0;a<nt;a++){add(1+a,mu(d2,p[a]),1);add(1+a,mu(dn,mu(p0,p[a])),6);add(1+a,mu(mu(p0,p0),p[a]),5);}
 for(int e=0;e<=2*(nt-1);e++){Q a=mu(e>0?p[1]:p[0],e>1?p[1]:p[0]);add(3+e,mu(dn,a),1);add(6+e,mu(dn,a),1);add(6+e,mu(p0,a),2);}
 for(int e=0;e<=3*(nt-1);e++)add(9+e,mu(mu(e>0?p[1]:p[0],e>1?p[1]:p[0]),e>2?p[1]:p[0]),1);
 for(auto&q:co)for(int i=L;i<40;i++)if(q[i]!=0){puts("lag overflow");return 1;}
 // operator programme: group words f^i, f^i g^j, f^i g^j then t_h
 struct Op{int8_t mp[60];int fld,tt;};vector<Op>sg,pr;struct Op3{int8_t mp[60];int8_t h;int b;};vector<Op3>tr;
 auto cl=[&](int i){return nt==2&&(i==2||i==3)?1:0;};
 for(int f=0;f<12;f++)for(int a=1;a<5;a++)for(int g2=f+1;g2<12;g2++)if(ad[f][g2]!=1)for(int b=1;b<5;b++){
   int r=nr[f][a],g3=fr[r][g2];int8_t mp[60];for(int s=0;s<60;s++)mp[s]=m[g3][b][m[f][a][s]];
   int r2=nr[g3][b];int e=cl(a)+cl(b);
   for(int h=g2+1;h<12;h++)if(!ad[f][g2]&&!ad[f][h]&&!ad[g2][h]){Op3 o;memcpy(o.mp,mp,60);o.h=fr[mt[r2][r]][h];o.b=e;tr.push_back(o);}}
 // pairs via t: f^i then t_g'
 struct P2{int f,a,g,fl;};vector<P2>p2;for(int f=0;f<12;f++)for(int g2=f+1;g2<12;g2++)if(ad[f][g2]!=1)for(int a=1;a<5;a++)p2.push_back({f,a,fr[nr[f][a]][g2],(ad[f][g2]==2?3:6)+cl(a)});
 auto okf=[&](size_t x){int u[8];for(int j=0;j<k;j++){u[j]=cor[x%60];x/=60;if(u[j]==cor[0])return false;for(int l=0;l<j;l++)if(u[l]==u[j])return false;}return true;};
 double F=1;for(int i=2;i<=20;i++)F*=i;F=F/2*pow(3,19)/60;for(int i=0;i<k;i++)F/=57-3*i;double A=1;for(int i=0;i<k;i++)A*=57-3*i;
 vector<vector<T>> z(L,vector<T>(n,0)),t(12*nt,vector<T>(n,0));vector<T>cum(n,0);
 for(int i=0;i<(int)d3.size()&&i<L;i++)z[i][st]+=(T)d3[i];
 double tot=0;
 for(int d=0;d<=D;d++){auto&S=z[d%L];double sm=0;
  #pragma omp parallel for reduction(+:sm)
  for(size_t x=0;x<n;x++){cum[x]+=S[x];sm+=(double)S[x];}
  tot+=sm;
  if(d<4||d>=D-1){size_t am=0;bool have=0;for(size_t x=0;x<n;x++)if((!have||cum[x]<cum[am])&&okf(x))am=x,have=1;
   double mn=(double)cum[am];size_t below=0;for(size_t x=0;x<n;x++)if((double)cum[x]<F&&okf(x))below++;
   printf("d %d layer %.10g avg %.5f MIN RATIO %.5f min/avg %.4f minW %s below %zu at",d,sm,tot/A/F,mn/F,mn/(tot/A),str(cum[am]).c_str(),below);for(int j=0;j<k;j++){printf(" %zu",am%60);am/=60;}puts("");fflush(stdout);}
#ifdef EXACT
  if(d==D){const unsigned P=getenv("PR")?atoll(getenv("PR")):2147483647u;vector<unsigned>q;for(size_t x=0;x<n;x++)if(okf(x))q.push_back(cum[x]%P);sort(q.begin(),q.end());unsigned long long h=1469598103934665603ull;for(unsigned a:q)h=(h^a)*1099511628211ull;printf("sorted-residue hash %016llx\n",h);}
#endif
  if(d==D)break;
  auto ix=[&](const auto*mp,const int*y){size_t r=0;for(int j=k-1;j>=0;j--)r=r*60+mp[y[j]];return r;};
  #pragma omp parallel for schedule(dynamic,4096)
  for(size_t x=0;x<n;x++){if(!okf(x))continue;int y[8];size_t q=x;for(int j=0;j<k;j++)y[j]=q%60,q/=60;
   for(int f=0;f<12;f++){if(nt==1)t[f][x]=S[ix(m[f][1],y)]+S[ix(m[f][2],y)]+S[ix(m[f][3],y)]+S[ix(m[f][4],y)];
    else t[2*f][x]=S[ix(m[f][1],y)]+S[ix(m[f][4],y)],t[2*f+1][x]=S[ix(m[f][2],y)]+S[ix(m[f][3],y)];}}
  #pragma omp parallel for schedule(dynamic,4096)
  for(size_t x=0;x<n;x++){if(!okf(x))continue;int y[8];size_t q=x;for(int j=0;j<k;j++)y[j]=q%60,q/=60;
   T w[13]={};w[0]=S[x];for(int f=0;f<12;f++)for(int e=0;e<nt;e++)w[1+e]+=t[nt*f+e][x];
   for(auto&o:p2){size_t j=ix(m[o.f][o.a],y);for(int e=0;e<nt;e++)w[o.fl+e]+=t[nt*o.g+e][j];}
   for(auto&o:tr){size_t j=ix(o.mp,y);for(int e=0;e<nt;e++)w[9+o.b+e]+=t[nt*o.h+e][j];}
   for(int l=1;l<L&&d+l<=D;l++){T a=0;for(int e=0;e<13;e++)if(co[e][l]!=0)a+=(T)co[e][l]*w[e];z[(d+l)%L][x]-=a;}}
  fill(S.begin(),S.end(),T(0));
 }}
