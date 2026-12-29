// Pack a stage A bitmap (or its complement) as nonzero rows. usage: sparse bitmap out 0|1(complement)
// layout: u64 off[NP+1] (rows before partition), u64 nz[NP*WR], u32 rk[NP*WR] (rank inside partition), 5-byte rows, 3 bytes padding
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
#include <thread>
#include <atomic>
using namespace std;typedef uint64_t u64;typedef uint32_t u32;typedef uint8_t u8;
int main(int,char**v){const int R=48*45*42,WR=(R+63)/64;const size_t PB=R*5+8,NP=39519;bool c=atoi(v[3]);const u64 M=(1ull<<39)-1;int f=open(v[1],O_RDONLY);const u8*B=(const u8*)mmap(0,NP*PB,PROT_READ,MAP_SHARED,f,0);assert(B!=MAP_FAILED);
 vector<u64> off(NP+1,0),nz(NP*WR,0);vector<u32> rk(NP*WR);auto par=[&](auto fn){atomic<size_t> ix{0};vector<thread> t;for(int i=0;i<4;i++)t.emplace_back([&]{for(size_t p;(p=ix++)<NP;)fn(p);});for(auto&x:t)x.join();};
 auto get=[&](size_t p,int r){u64 w;memcpy(&w,B+p*PB+5*(size_t)r,8);return (c?~w:w)&M;};atomic<u64> bits{0};
 par([&](size_t p){u32 n=0;u64 b=0;for(int r=0;r<R;r++){if(r%64==0)rk[p*WR+r/64]=n;u64 w=get(p,r);if(w){nz[p*WR+r/64]|=1ull<<(r&63);n++;b+=__builtin_popcountll(w);}}off[p+1]=n;bits+=b;});
 for(size_t p=0;p<NP;p++)off[p+1]+=off[p];int o=open(v[2],O_RDWR|O_CREAT|O_TRUNC,0644);auto wr=[&](const void*d,size_t n){const char*q=(const char*)d;while(n){ssize_t k=write(o,q,min(n,(size_t)1<<30));assert(k>0);q+=k;n-=k;}};wr(off.data(),8*(NP+1));wr(nz.data(),8*nz.size());wr(rk.data(),4*rk.size());size_t h=8*(NP+1)+8*nz.size()+4*rk.size();
 int e=ftruncate(o,h+5*off[NP]+3);assert(!e);par([&](size_t p){size_t n=off[p+1]-off[p];if(!n)return;vector<u8> b(5*n+8);size_t k=0;for(int r=0;r<R;r++){u64 w=get(p,r);if(w)memcpy(&b[5*k++],&w,5);}assert(k==n);ssize_t z=pwrite(o,b.data(),5*n,h+5*off[p]);assert(z==(ssize_t)(5*n));});
 printf("rows %lu bits %lu bytes %zu\n",off[NP],(u64)bits,h+5*off[NP]+3);}
