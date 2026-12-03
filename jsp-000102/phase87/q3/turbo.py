from fast import source as original
from groups import HERE
def source():
 s=original().decode()
 x='for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);'
 y='Graph ground=graph(ops[k].apply(N)),images[32];'
 z=' int used=0;'
 assert all(s.count(x)==1 for x in (x,y,z))
 s=s.replace(x,'''string path=string(av[0])+".atlas";
  if(gap==2&&filesystem::exists(path)){
      ifstream f(path,ios::binary);
      G g;
      while(f.read((char*)&g,sizeof(g)))small.insert(small.end(),g);
      assert(f.eof()&&small.size()==337256);
  }else{
    '''+x+'''
    if(gap==2){
        assert(small.size()==337256);
        ofstream f(path,ios::binary);
        for(auto &g:small)f.write((char*)&g,sizeof(g));
        f.close();assert(f);
    }
  }''')
 s=s.replace(z,''' static __m256i image[24][5][2][256];
 for(int k=0;k<24;k++)for(int i=0;i<5;i++)for(int p=0;p<2;p++)
 for(int w=0;w<256;w++){
   G g{};g[i]=w<<(p*8);
   Graph u=graph(ops[32*k].apply(g));
   image[k][i][p][w]=_mm256_loadu_si256((__m256i*)u.data());
 }
 '''+z)
 s=s.replace(y,'''Graph ground,images[32];__m256i u=_mm256_setzero_si256();
      for(int b=0;b<5;b++)u|=image[k/32][b][0][N[b]&255]|image[k/32][b][1][N[b]>>8];
      _mm256_storeu_si256((__m256i*)ground.data(),u);''')
 return s.encode()
