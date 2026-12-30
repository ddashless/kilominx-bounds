// level counts in the fifth-turn metric from solved, positions up to whole rotation; one per symmetry class not used, plain sets
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef array<u8,20> E;typedef unsigned __int128 K;
int main(int ac,char**av){ifstream f("geom.txt");int x;for(int i=0;i<60;i++)f>>x;static u8 T[48][60],S[120][60];int w[48],fl[120];for(int i=0;i<48;i++){f>>x>>w[i];for(int j=0;j<60;j++){f>>x;T[i][j]=x;}}for(int i=0;i<120;i++){f>>fl[i];for(int j=0;j<60;j++){f>>x;S[i][j]=x;}}assert(f.good());
 vector<int> g;for(int i=0;i<48;i++)if(w[i]==1||w[i]==4)g.push_back(i);int R[60];for(int r=0;r<120;r++)if(!fl[r])for(int y=0;y<60;y++)if(S[r][y]==0)R[y]=r;
 auto key=[&](E e){u8*r=S[R[e[0]]];K k=0;for(auto y:e)k=k*60+r[y];return k;};auto un=[&](K k){E e;for(int i=19;i>=0;i--){e[i]=k%60;k/=60;}return e;};
 E id;for(int i=0;i<20;i++)id[i]=3*i;vector<K> a,b={key(id)};int D=atoi(av[1]);for(int d=1;d<=D;d++){vector<K> n;n.reserve(b.size()*24);for(K k:b){E e=un(k);for(int m:g){E o;for(int i=0;i<20;i++)o[i]=T[m][e[i]];n.push_back(key(o));}}sort(n.begin(),n.end());n.erase(unique(n.begin(),n.end()),n.end());vector<K> c;for(K k:n)if(!binary_search(a.begin(),a.end(),k)&&!binary_search(b.begin(),b.end(),k))c.push_back(k);a.swap(b);b.swap(c);printf("%d %zu ratio %.3f\n",d,b.size(),(double)b.size()/a.size());fflush(stdout);}}
