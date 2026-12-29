// Region test: from my own level-10 table, list the stage 1 positions needing 11, then look for full 20-corner arrangements that need 11 for
// all 30 adjacent face pairs. Here the positions come from lists. usage: reg25 out threads file...  (8 bytes per position)
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
#include <fcntl.h>
using namespace std;typedef uint64_t u64;typedef uint8_t u8;static int T[48][60],SY[120][60],FL[120],CF[20][3];
int main(int ac,char**av){int TH=atoi(av[2]);{ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(auto&t:T){int a,b;f>>a>>b;for(int&x:t)f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};vector<int> e,a,b;for(int c=0;c<20;c++){if(has(c,0)&&has(c,1))e.push_back(c);else if(has(c,0))a.push_back(c);else if(has(c,1))b.push_back(c);}
 auto nb=[&](int c,int d){int n=0;for(int x:CF[c])n+=has(d,x);return n==2;};auto mid=[&](vector<int>&v){for(int i=0;i<3;i++)if(!nb(v[i],e[0])&&!nb(v[i],e[1])){swap(v[i],v[1]);return;}abort();};mid(a);mid(b);
 int cub[8]={e[0],e[1],a[0],a[1],a[2],b[0],b[2],b[1]};int slot[20];fill(slot,slot+20,-1);for(int i=0;i<8;i++)slot[cub[i]]=i;const int H=3*cub[0];int rotTo[60];for(int x=0;x<60;x++)for(int r=0;r<120;r++)if(!FL[r]&&SY[r][x]==H)rotTo[x]=r;
 vector<int> sg;for(int s=0;s<120;s++){bool ok=true;for(int c:cub)ok&=slot[SY[s][3*c]/3]>=0;if(ok)sg.push_back(s);}auto back=[](int l,int k){return l/3*3+(l%3+3-k)%3;};
 typedef array<int,8> St;auto norm=[&](St s){auto r=SY[rotTo[s[0]]];for(int&x:s)x=r[x];return s;};auto conj=[&](const St&s,int g){St o;for(int i=0;i<8;i++){int y=SY[g][3*cub[i]];o[slot[y/3]]=back(SY[g][s[i]],y%3);}return norm(o);};
 vector<int> qs;set<int> dn;for(int q=0;q<60;q++){if(q/3==cub[0]||dn.count(q))continue;for(int g:sg){int y0=SY[g][3*cub[0]],y1=SY[g][3*cub[1]];int o[2];o[slot[y0/3]]=back(SY[g][H],y0%3);o[slot[y1/3]]=back(SY[g][q],y1%3);dn.insert(SY[rotTo[o[0]]][o[1]]);}qs.push_back(q);}
 auto key=[](const St&s){u64 k=0;for(int i=1;i<8;i++)k=k<<6|s[i];return k;};

 vector<int> so;for(int c=0;c<20;c++)if(has(c,0)||has(c,1))so.push_back(c);vector<St> L;/*one per symmetry orbit*/vector<u64> all;
 for(int q=3;q<ac;q++){FILE*f=fopen(av[q],"rb");assert(f);u8 b[8];size_t n=0;while(fread(b,1,8,f)==8){St s;for(int i=0;i<8;i++)s[slot[so[i]]]=b[i];s=norm(s);u64 m=~0ull;for(int g:sg){u64 k=key(conj(s,g));all.push_back(k);m=min(m,k);}St t;for(int i=7;i>=1;i--)t[i]=m&63,m>>=6;t[0]=H;L.push_back(t);n++;}fclose(f);printf("%s: %zu\n",av[q],n);}
 sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());
 struct Hs{vector<u64> t;size_t M;size_t at(u64 k)const{k*=0x9e3779b97f4a7c15ull;return (k^k>>32)&M;}int count(u64 k)const{for(size_t i=at(k);t[i]!=~0ull;i=(i+1)&M)if(t[i]==k)return 1;return 0;}}D;D.M=(1<<27)-1;D.t.assign(D.M+1,~0ull);assert(all.size()<D.M/2);for(u64 k:all){size_t i=D.at(k);while(D.t[i]!=~0ull)i=(i+1)&D.M;D.t[i]=k;}
 printf("cosets %zu\n",all.size());vector<u64>().swap(all);mutex mu;
 printf("positions beyond the table: %zu\n",L.size());fflush(stdout);
 // adjacent face pairs, each with a rotation taking it to faces 0,1
 struct Pr{int g;vector<int> c;};vector<Pr> pr;for(int f=0;f<12;f++)for(int h=f+1;h<12;h++){int n=0;Pr p;p.g=-1;for(int c=0;c<20;c++){n+=has(c,f)&&has(c,h);if(has(c,f)||has(c,h))p.c.push_back(c);}if(n!=2)continue;for(int s=0;s<120&&p.g<0;s++)if(!FL[s]){bool ok=true;for(int c:p.c)ok&=slot[SY[s][3*c]/3]>=0;if(ok)p.g=s;}assert(p.g>=0&&p.c.size()==8);pr.push_back(p);}assert(pr.size()==30);
 typedef array<signed char,20> Fu;auto hard=[&](const Fu&s,const Pr&p){St o;for(int c:p.c){int y=SY[p.g][3*c];o[slot[y/3]]=back(SY[p.g][s[c]],y%3);}return D.count(key(norm(o)))>0;};
 vector<Fu> cur;for(auto&s:L){Fu f;f.fill(-1);for(int i=0;i<8;i++)f[cub[i]]=s[i];cur.push_back(f);}vector<bool> kn(20,false),us(30,false);for(int c:cub)kn[c]=true;for(int i=0;i<30;i++){bool ok=true;for(int c:pr[i].c)ok&=kn[c];if(ok){us[i]=true;for(auto&f:cur)if(!hard(f,pr[i])){puts("SELF TEST FAILED");return 1;}}}
 for(int st=2;st<=30;st++){int bi=-1,bn=99;for(int i=29;i>=0;i--)if(!us[i]){int n=0;for(int c:pr[i].c)n+=!kn[c];if(n<bn)bn=n,bi=i;}us[bi]=true;vector<int> nw;for(int c:pr[bi].c)if(!kn[c])nw.push_back(c),kn[c]=true;vector<Fu> nx;atomic<size_t> i2{0};vector<thread> th;for(int w=0;w<TH;w++)th.emplace_back([&]{vector<Fu> my;while(1){size_t i=i2++;if(i>=cur.size())break;Fu s=cur[i];auto rec=[&](auto&&self,size_t d)->void{if(d==nw.size()){if(hard(s,pr[bi]))my.push_back(s);return;}for(int l=0;l<60;l++){bool ok=true;for(int c=0;c<20;c++)if(s[c]>=0&&s[c]/3==l/3)ok=false;if(ok){s[nw[d]]=l;self(self,d+1);s[nw[d]]=-1;}}};rec(rec,0);}lock_guard<mutex> l(mu);nx.insert(nx.end(),my.begin(),my.end());});for(auto&t:th)t.join();cur.swap(nx);printf("pairs %d, new corners %zu, still hard for all: %zu\n",st,nw.size(),cur.size());fflush(stdout);if(cur.empty())break;}
 {FILE*f=fopen(av[1],"wb");for(auto&s:cur)fwrite(s.data(),1,20,f);fclose(f);}size_t ev=0;for(auto&s:cur){vector<bool> v(20,false);int cy=0,tw=0;for(int i=0;i<20;i++){tw+=s[i]%3;if(!v[i]){cy++;for(int j=i;!v[j];j=s[j]/3)v[j]=true;}}bool good=!((20-cy)%2)&&tw%3==0;ev+=good;if(cur.size()<200)printf("survivor: %s permutation, twist sum mod 3 = %d:",(20-cy)%2?"ODD":"EVEN",tw%3);if(cur.size()<200){for(int x:s)printf(" %d",x);puts("");}}printf("survivors that are real positions: %zu\nDONE\n",ev);}
