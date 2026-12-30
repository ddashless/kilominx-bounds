// Shared by gen and mm. Model: 60 stickers (3*corner+k) from geom.txt, written earlier from face adjacency alone.
// An element e maps a corner c to the sticker its first sticker sits on. Positions count up to whole rotation (left factor).
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
using namespace std;typedef uint8_t u8;typedef uint32_t u32;typedef uint64_t u64;typedef unsigned __int128 K;typedef array<u8,20> E;
#define CHECK(x) do{if(!(x)){printf("CHECK FAILED line %d: %s\n",__LINE__,#x);fflush(stdout);_exit(1);}}while(0)
static u8 T[48][60],S[120][60];static int wt[48],fl[120],R[60],Rinv[60];static vector<int> gens;static int C5[5],O15[15];static u8 P[60];static vector<int> Gs;
static const int HH=0;
static double now(){static auto t=chrono::steady_clock::now();return chrono::duration<double>(chrono::steady_clock::now()-t).count();}
static inline u8 im(const E&e,int s){return e[s/3]/3*3+(e[s/3]%3+s%3)%3;}
static inline E mulE(const E&a,const E&b){E r;for(int c=0;c<20;c++)r[c]=im(a,b[c]);return r;}
static inline E rotE(int r,const E&a){E o;for(int c=0;c<20;c++)o[c]=S[r][a[c]];return o;}
static inline E invE(const E&a){E r;for(int c=0;c<20;c++)r[a[c]/3]=3*c+(3-a[c]%3)%3;return r;}
static E idE(){E e;for(int c=0;c<20;c++)e[c]=3*c;return e;}
static inline E normE(const E&e){return rotE(R[e[C5[0]]],e);}           // sticker of the first class corner goes to HH
static void loadGeo(const char*pos,const char*cls){ifstream f("geom.txt");int x;for(int i=0;i<60;i++)f>>x;for(int i=0;i<48;i++){f>>x>>wt[i];for(int j=0;j<60;j++){f>>x;T[i][j]=x;}}for(int i=0;i<120;i++){f>>fl[i];for(int j=0;j<60;j++){f>>x;S[i][j]=x;}}CHECK(f.good());
 for(int i=0;i<48;i++)if(wt[i]==1||wt[i]==4)gens.push_back(i);CHECK(gens.size()==24);fill(R,R+60,-1);for(int r=0;r<120;r++)if(!fl[r])for(int y=0;y<60;y++)if(S[r][y]==HH){CHECK(R[y]<0);R[y]=r;}
 for(int y=0;y<60;y++){int r=R[y];Rinv[y]=-1;for(int q=0;q<120;q++)if(!fl[q]){bool ok=true;for(int z=0;z<60;z++)ok&=S[q][S[r][z]]==z;if(ok)Rinv[y]=q;}CHECK(Rinv[y]>=0);}
 for(int i=0;i<48;i++)for(int s=0;s<60;s++)CHECK(T[i][s]==T[i][s/3*3]/3*3+(T[i][s/3*3]%3+s%3)%3);
 {ifstream g(pos);string l;CHECK(getline(g,l));istringstream a(l);for(int i=0;i<60;i++){CHECK(a>>x);P[i]=x;}getline(g,l);istringstream b(l);while(b>>x)Gs.push_back(x);}
 {istringstream a(cls);for(int i=0;i<5;i++)CHECK(a>>C5[i]);}int n=0;for(int c=0;c<20;c++)if(find(C5,C5+5,c)==C5+5)O15[n++]=c;CHECK(n==15);}
static E tE(int t){E e;for(int c=0;c<20;c++)e[c]=T[t][3*c];return e;}
static E pE(){E e;for(int c=0;c<20;c++)e[c]=P[3*c];return e;}
static inline K packE(const E&e){K k=0;for(auto y:e)k=k*60+y;return k;}static inline E unE(K k){E e;for(int i=19;i>=0;i--){e[i]=k%60;k/=60;}return e;}
static const u32 NKEY=60*60*60*60;static inline u32 ckey(int a,int b,int c,int d){return ((a*60+b)*60+c)*60+d;}
static inline u32 keyE(const E&n){return ckey(n[C5[1]],n[C5[2]],n[C5[3]],n[C5[4]]);}
template<class F>void par(size_t n,size_t st,F f){atomic<size_t> i{0};vector<thread> t;for(int w=0;w<4;w++)t.emplace_back([&]{while(1){size_t a=i.fetch_add(st);if(a>=n)break;f(a,min(n,a+st));}});for(auto&x:t)x.join();}
