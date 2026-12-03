"""A gap-two atlas lives only in the same fresh directory as the compiled worker."""
from engine import *
def src():
 s=source().decode()
 x='for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);'
 assert s.count(x)==1
 return s.replace(x,'''string path=string(av[0])+".atlas";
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
  }''').encode()
