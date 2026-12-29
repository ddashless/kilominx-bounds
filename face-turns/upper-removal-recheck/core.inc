 {ifstream f("geom.txt");for(auto&c:CF)for(int&x:c)f>>x;for(auto&t:T){int a,b;f>>a>>b;for(int&x:t)f>>x;}for(int i=0;i<120;i++){f>>FL[i];for(int&x:SY[i])f>>x;}assert(f.good());}
 auto has=[&](int c,int f){return CF[c][0]==f||CF[c][1]==f||CF[c][2]==f;};
 // faces 0 and 1 are adjacent. e1,e2 shared; a2,b2 the corners opposite the shared edge
 vector<int> e,a,b;for(int c=0;c<20;c++){if(has(c,0)&&has(c,1))e.push_back(c);else if(has(c,0))a.push_back(c);else if(has(c,1))b.push_back(c);}assert(e.size()==2&&a.size()==3&&b.size()==3);
 auto nb=[&](int c,int d){int n=0;for(int x:CF[c])n+=has(d,x);return n==2;};
 auto mid=[&](vector<int>&v){for(int i=0;i<3;i++)if(!nb(v[i],e[0])&&!nb(v[i],e[1])){swap(v[i],v[1]);return;}abort();};mid(a);mid(b);
 int cub[8]={e[0],e[1],a[0],a[1],a[2],b[0],b[2],b[1]};int slot[20];fill(slot,slot+20,-1);for(int i=0;i<8;i++)slot[cub[i]]=i;const int H=3*cub[0];
 int rotTo[60];for(int x=0;x<60;x++){int n=0;for(int r=0;r<120;r++)if(!FL[r]&&SY[r][x]==H)rotTo[x]=r,n++;assert(n==1);}
 vector<int> sg;for(int s=0;s<120;s++){bool ok=true;for(int c:cub)ok&=slot[SY[s][3*c]/3]>=0;if(ok)sg.push_back(s);}assert(sg.size()==4);
 auto back=[](int l,int k){return l/3*3+(l%3+3-k)%3;};
 typedef array<int,8> St;auto norm=[&](St s){auto&r=SY[rotTo[s[0]]];for(int&x:s)x=r[x];return s;};
 auto conj=[&](const St&s,int g){St o;for(int i=0;i<8;i++){int y=SY[g][3*cub[i]];/*piece i goes to piece y/3*/int l=SY[g][s[i]];o[slot[y/3]]=back(l,0);int k=y%3;/*s'(3c'+k)=l*/o[slot[y/3]]=FL[g]?l:l;o[slot[y/3]]=back(l,k);}return norm(o);};
 // chunks
 vector<int> qs;map<int,int> qi;map<int,pair<int,int>> can;vector<int> w;
 for(int q=0;q<60;q++){if(q/3==cub[0]||qi.count(q))continue;/*orbit of q under the symmetries: depends on e1,e2 only*/set<int> ob;auto img=[&](int q2,int g){St s;s.fill(0);s[0]=H;s[1]=q2;int y0=SY[g][3*cub[0]],y1=SY[g][3*cub[1]];St o;o.fill(0);o[slot[y0/3]]=back(SY[g][H],y0%3);o[slot[y1/3]]=back(SY[g][q2],y1%3);return norm(o)[1];};
   for(int g:sg)ob.insert(img(q,g));for(int z:ob)qi[z]=-2;int id=qs.size();qs.push_back(q);w.push_back(ob.size());for(int z:ob){for(int g:sg)if(img(z,g)==q){can[z]={id,g};break;}assert(can.count(z));}}
 assert(can.size()==57);int NC=qs.size();printf("chunks %d, %.1f GB per level\n",NC,NC*CB/1e9);
 // local numbering of the 54 free stickers for a given e2 location
 auto toL=[&](int q,int*L){int n=0;for(int c=0;c<20;c++)for(int k=0;k<3;k++)L[3*c+k]=(c==cub[0]||c==q/3)?-1:n++;assert(n==54);};
 // op: our state s in chunk qd -> canonical image of (turn m applied, then symmetry g)
 auto mkop=[&](int qd,int m){int t0=T[m][H];auto&R=SY[rotTo[t0]];int q1=R[T[m][qd]];auto [id,g]=can[q1];Op o;o.src=id;o.g=g;
   St base;base.fill(0);auto apply=[&](const St&s){St z;for(int i=0;i<8;i++)z[i]=T[m][s[i]];return conj(norm(z),g);};
   int Ld[60],Ls[60],inv[54];toL(qd,Ld);toL(qs[id],Ls);for(int x=0;x<60;x++)if(Ld[x]>=0)inv[Ld[x]]=x;
   memset(o.f,63,sizeof o.f);for(int l=0;l<54;l++){St s;s[0]=H;s[1]=qd;for(int i=2;i<8;i++)s[i]=inv[l];St z=apply(s);assert(z[0]==H&&z[1]==qs[id]);
     for(int i=2;i<8;i++){int y=slot[SY[g][3*cub[i]]/3];assert(y>=2);o.pi[i-2]=y-2;o.f[i-2][l]=Ls[z[y]];assert(Ls[z[y]]>=0);}}
   o.same=true;for(int i=0;i<6;i++)o.same&=o.pi[i]==i;o.fastlast=o.pi[5]==5;return o;};
 vector<vector<Op>> ops(NC);for(int c=0;c<NC;c++)for(int m=0;m<48;m++)ops[c].push_back(mkop(qs[c],m));
 // images of our own chunk states under the symmetries fixing the chunk are covered because the stored set is symmetric
 auto rowidx=[](const int*t){static const int B[5]={54,51,48,45,42};size_t r=0;for(int i=0;i<5;i++){int v=t[i];for(int j=0;j<i;j++)v-=3*(t[j]/3<t[i]/3);r=r*B[i]+v;}return r;};
 auto valid=[](const int*t){u64 v=M54;for(int i=0;i<5;i++)v&=~(7ull<<t[i]/3*3);return v;};
 auto par=[&](size_t N,size_t ch,auto fn){atomic<size_t> ix{0};vector<thread> th;for(int k=0;k<TH;k++)th.emplace_back([&]{while(1){size_t a=ix.fetch_add(ch);if(a>=N)break;fn(a,min(N,a+ch));}});for(auto&t:th)t.join();};
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
