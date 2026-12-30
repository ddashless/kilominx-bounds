// low POSFILE [seed] : is there any solution of cost 0..14?  ball(7) against ball(7)*p. With a seed, p is replaced by a random product of 14 turns (must be found).
#include "com.h"
static u64 h(K k){u64 a=(u64)k*0x9e3779b97f4a7c15ull,b=(u64)(k>>64);a^=a>>32;a=(a+b)*0xd6e8feb86659fd93ull;a^=a>>29;return a*0xbf58476d1ce4e5b9ull;}
static void psort(vector<u64>&v){size_t n=v.size(),q=n/4;par(4,1,[&](size_t a,size_t){sort(v.begin()+a*q,a==3?v.end():v.begin()+(a+1)*q);});inplace_merge(v.begin(),v.begin()+q,v.begin()+2*q);inplace_merge(v.begin()+2*q,v.begin()+3*q,v.end());inplace_merge(v.begin(),v.begin()+2*q,v.end());}
int main(int ac,char**av){loadGeo(av[1],"0 1 2 3 4");E p=pE();if(ac>2){mt19937 r(atoi(av[2]));p=idE();for(int i=0;i<14;i++)p=mulE(tE(gens[r()%24]),p);}
 int fd=open("ball.bin",O_RDONLY);struct stat st;CHECK(!fstat(fd,&st));size_t N=st.st_size/16;CHECK(N==269867489);
 vector<u64> A(N),B(N);atomic<size_t> eq{0};
 par(N,1<<20,[&](size_t a,size_t b){vector<K> k(b-a);CHECK(pread(fd,k.data(),(b-a)*16,a*16)==(ssize_t)((b-a)*16));posix_fadvise(fd,a*16,(b-a)*16,POSIX_FADV_DONTNEED);for(size_t i=a;i<b;i++){A[i]=h(k[i-a]);B[i]=h(packE(normE(mulE(unE(k[i-a]),p))));}});
 psort(A);psort(B);CHECK(is_sorted(A.begin(),A.end())&&is_sorted(B.begin(),B.end()));size_t da=0,db=0,c=0;for(size_t i=1;i<N;i++){da+=A[i]==A[i-1];db+=B[i]==B[i-1];}
 for(size_t i=0,j=0;i<N&&j<N;){if(A[i]<B[j])i++;else if(A[i]>B[j])j++;else{c++;i++;}}
 printf("%s: %zu against %zu positions, repeated keys %zu %zu, common %zu  t=%.0f\n",ac>2?"planted cost 14":"position",N,N,da,db,c,now());puts("DONE");}
