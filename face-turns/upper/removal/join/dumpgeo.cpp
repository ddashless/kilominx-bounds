#include "../../geo.h"
int main(){static Geo g;for(auto&c:g.cf)printf("%d %d %d\n",c[0],c[1],c[2]);for(auto&m:g.mv){for(int i=0;i<60;i++)printf("%d ",m.p[i]);puts("");}}
