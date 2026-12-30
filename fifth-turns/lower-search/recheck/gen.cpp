// gen ball.bin D : all positions within D of solved (128-bit keys, up to rotation), level by level, in 16 parts
#include "com.h"
int main(int ac,char**av){loadGeo(av[3],"0 1 2 3 4");int D=atoi(av[2]);const int Z=16;auto part=[&](K k){return (int)(((u64)(k^(k>>61))*0x9e3779b97f4a7c15ull)>>60);};vector<E> tn;for(int g:gens)tn.push_back(tE(g));
 vector<vector<K>> a(Z),b(Z);K s=packE(normE(idE()));b[part(s)].push_back(s);FILE*o=fopen(av[1],"wb");CHECK(o);CHECK(fwrite(&s,16,1,o)==1);size_t tot=1;printf("0 1\n");
 for(int d=1;d<=D;d++){vector<vector<K>> c(Z);for(int z0=0;z0<Z;z0+=4){vector<thread> t;for(int z=z0;z<z0+4;z++)t.emplace_back([&,z]{vector<K> n;size_t q=0;for(auto&v:b)q+=v.size();n.reserve(q*24/Z*11/10+1000);for(auto&v:b)for(K k:v){E e=unE(k);for(auto&m:tn){K y=packE(normE(mulE(m,e)));if(part(y)==z)n.push_back(y);}}sort(n.begin(),n.end());n.erase(unique(n.begin(),n.end()),n.end());for(K y:n)if(!binary_search(a[z].begin(),a[z].end(),y)&&!binary_search(b[z].begin(),b[z].end(),y))c[z].push_back(y);c[z].shrink_to_fit();});for(auto&x:t)x.join();}
  size_t m=0;for(auto&v:c){m+=v.size();CHECK(fwrite(v.data(),16,v.size(),o)==v.size());}tot+=m;printf("%d %zu  t=%.0f\n",d,m,now());fflush(stdout);a.swap(b);b.swap(c);}
 CHECK(!fclose(o));printf("total %zu\nDONE\n",tot);}
