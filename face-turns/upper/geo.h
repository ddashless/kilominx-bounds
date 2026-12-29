// Kilominx geometry in the frame that keeps corner c0 fixed (48 moves).
// A cubie's state is a sticker index 3*corner+twist (0..59). Moves are permutations of stickers.
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef unsigned char u8; typedef uint64_t u64; typedef uint32_t u32;
typedef array<double,3> V3;
static double dot(V3 a,V3 b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static V3 cross(V3 a,V3 b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static V3 rot(V3 v,V3 k,double t){double n=sqrt(dot(k,k));for(auto&x:k)x/=n;V3 c=cross(k,v);double d=dot(k,v);V3 r;for(int i=0;i<3;i++)r[i]=v[i]*cos(t)+c[i]*sin(t)+k[i]*d*(1-cos(t));return r;}
struct Move{alignas(64) u8 p[64]; int face,pw;};
struct Geo{
  vector<V3> C,F; int cf[20][3]; // corner -> its 3 faces, counterclockwise
  vector<int> fc[12]; bool adj[12][12];
  int order[20]; // corner label
  vector<Move> mv; // 48 moves
  int sid(int c,int f){for(int k=0;k<3;k++)if(cf[c][k]==f)return 3*c+k;return -1;}
  int findC(V3 v){int b=0;for(int i=1;i<20;i++)if(dot(v,C[i])>dot(v,C[b]))b=i;assert(dot(v,C[b])>0.999*dot(C[b],C[b]));return b;}
  int findF(V3 v){int b=0;for(int i=1;i<12;i++)if(dot(v,F[i])>dot(v,F[b]))b=i;assert(dot(v,F[b])>0.999*dot(F[b],F[b]));return b;}
  // faces A,B adjacent: region Q=A∪B solved first. labels: 0..11 free corners, 12..14 rest of B, 15..18 rest of A, 19=c0 (in A only or shared)
  Geo(){
    double g=(1+sqrt(5))/2;
    for(int a=-1;a<2;a+=2)for(int b=-1;b<2;b+=2){for(int c=-1;c<2;c+=2)C.push_back({(double)a,(double)b,(double)c});
      C.push_back({0,a/g,b*g});C.push_back({a/g,b*g,0});C.push_back({b*g,0,a/g});
      F.push_back({0,(double)a*g,(double)b});F.push_back({(double)a*g,(double)b,0});F.push_back({(double)b,0,(double)a*g});}
    auto inc=[&](int f,int c){return dot(F[f],C[c])>2.6;}; // g^2=2.618
    for(int i=0;i<12;i++)for(int j=0;j<12;j++)adj[i][j]=i!=j&&dot(F[i],F[j])>1;
    int A=0,B=0;while(!adj[A][B])B++;
    vector<int> inA,inB,rest,sh;
    for(int c=0;c<20;c++){bool a=inc(A,c),b=inc(B,c);if(a&&b)sh.push_back(c);else if(a)inA.push_back(c);else if(b)inB.push_back(c);else rest.push_back(c);}
    for(int c:sh)inA.push_back(c);assert(sh.size()==2&&inA.size()==5&&inB.size()==3&&rest.size()==12);
    vector<V3> D;for(int c:rest)D.push_back(C[c]);for(int c:inB)D.push_back(C[c]);for(int c:inA)D.push_back(C[c]);C=D;
    for(int c=0;c<20;c++){vector<int> f;for(int i=0;i<12;i++)if(inc(i,c))f.push_back(i),fc[i].push_back(c);assert(f.size()==3);
      if(dot(cross(F[f[0]],F[f[1]]),C[c])*0+dot(cross(F[f[0]],F[f[1]]),F[f[2]])<0)swap(f[1],f[2]);for(int k=0;k<3;k++)cf[c][k]=f[k];}
    for(int f=0;f<12;f++){assert(fc[f].size()==5);bool has0=count(fc[f].begin(),fc[f].end(),19);
      for(int w=1;w<5;w++){Move m;m.face=f;m.pw=w;for(int i=0;i<64;i++)m.p[i]=i;
        double t=2*M_PI/5*w*(has0?-1:1);
        for(int c=0;c<20;c++){bool on=count(fc[f].begin(),fc[f].end(),c);if(on==has0)continue;
          int c2=findC(rot(C[c],F[f],t));for(int k=0;k<3;k++)m.p[3*c+k]=sid(c2,findF(rot(F[cf[c][k]],F[f],t)));}
        mv.push_back(m);}}
    // sanity: order 5, twist preserving
    for(auto&m:mv)for(int s=0;s<60;s++){assert(m.p[s]/3==m.p[s/3*3]/3);assert(m.p[s]%3==(m.p[s/3*3]%3+s%3)%3);int x=s;for(int i=0;i<5;i++)x=m.p[x];assert(x==s);}
  }
  bool commute(int a,int b){for(int s=0;s<60;s++)if(mv[a].p[mv[b].p[s]]!=mv[b].p[mv[a].p[s]])return false;return true;}
};
// BFS of a tuple of k cubies in base-57 index, using given moves; returns distance table
static vector<u8> bfs(const Geo&g,const vector<int>&cub,const vector<int>&ms,vector<u64>&cnt,int base=57){
  size_t N=1;int k=cub.size();for(int i=0;i<k;i++)N*=base;vector<u8> d(N,255);size_t s=0;for(int c:cub)s=s*base+3*c;d[s]=0;vector<u32> cur{(u32)s};int L=0;cnt.clear();
  while(cur.size()){cnt.push_back(cur.size());vector<u32> nx;for(u32 x:cur){int t[8];size_t y=x;for(int i=k-1;i>=0;i--){t[i]=y%base;y/=base;}
      for(int m:ms){size_t z=0;for(int i=0;i<k;i++)z=z*base+g.mv[m].p[t[i]];if(d[z]==255){d[z]=L+1;nx.push_back(z);}}}
    cur.swap(nx);L++;}
  return d;}
