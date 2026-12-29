// merge table prefix : sets the listed (row,bit) entries in a packed stage 1 table, chunk by chunk, and prints the new count
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
using namespace std;typedef uint64_t u64;typedef uint8_t u8;static const size_t ROWS=54ull*51*48*45*42,CB=ROWS*5+64;
int main(int ac,char**av){int fd=open(av[1],O_RDWR);assert(fd>=0);vector<u8> S(CB+8),E;u64 add=0,ent=0;static const int B[5]={54,51,48,45,42};for(int c=0;c<22;c++){string n=string(av[2])+"."+to_string(c);int f=open(n.c_str(),O_RDONLY);if(f<0)continue;struct stat st;fstat(f,&st);assert(st.st_size%5==0);E.resize(st.st_size+8);for(size_t x=0;x<(size_t)st.st_size;){ssize_t g=read(f,&E[x],min<size_t>(st.st_size-x,1<<30));assert(g>0);x+=g;}close(f);for(size_t x=0;x<CB;){ssize_t g=pread(fd,&S[x],min<size_t>(CB-x,1<<30),c*CB+x);assert(g>0);x+=g;}
  size_t N=st.st_size/5;atomic<u64> ad{0};vector<thread> th;for(int w=0;w<4;w++)th.emplace_back([&,w]{u64 a=0;for(size_t i=N*w/4;i<N*(w+1)/4;i++){if(i+16<N){u64 z;memcpy(&z,&E[5*(i+16)],8);z&=(1ull<<40)-1;__builtin_prefetch(&S[(z>>6)*5]);}u64 v;memcpy(&v,&E[5*i],8);v&=(1ull<<40)-1;size_t r=v>>6;int b=v&63;assert(r<ROWS&&b<54);/*row number back to its five local numbers*/int d[5];size_t z=r;for(int j=4;j>=0;j--)d[j]=z%B[j],z/=B[j];u64 V=(1ull<<54)-1;for(int j=0;j<5;j++){u64 m=0;/*d[j]-th free sticker*/m=_pdep_u64(1ull<<d[j],V);int t=__builtin_ctzll(m);V&=~(7ull<<t/3*3);}assert(V>>b&1);int k=__builtin_popcountll(V&((1ull<<b)-1));u8 m=1<<(k&7);u8 o=__atomic_fetch_or(&S[5*r+k/8],m,__ATOMIC_RELAXED);a+=!(o&m);}ad+=a;});for(auto&t:th)t.join();
  for(size_t x=0;x<CB;){ssize_t g=pwrite(fd,&S[x],min<size_t>(CB-x,1<<30),c*CB+x);assert(g>0);x+=g;}add+=ad;ent+=N;}fsync(fd);printf("entries %lu, newly set %lu\n",ent,add);}
