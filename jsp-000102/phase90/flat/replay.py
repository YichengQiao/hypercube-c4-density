"""Full fresh replay with explicit physical witnesses for every identification."""
from flat import *
certificate=r"""
  {
    // Reconstruct the physical slot addresses under the announced motion.
    int used=0;
    for(int i=0;i<8;i++){
      int a=mv[1<<i];assert(a>=1 && a<=128 && !(a&(a-1)) && !(used&a));
      used|=a;
    }
    static unsigned char toggle[65536]={};
    int size=0;
    for(int e:w){
        int o=(e/8)^m,z=0;
        for(int i=0;i<8;i++)if(o>>i&1)z|=mv[1<<i];
        int a=mv[1<<(e%8)];z&=~a;
        for(int b=1;b<256;b*=2)if(b!=a){
            int f=256*(z&~b)+a+b;
            size+=1-2*int(toggle[f]);toggle[f]^=1;
        }
    }
    assert(size==57);
    for(int f:C){assert(toggle[f]);toggle[f]=0;}
  }
"""
def main(ns):
 init();start=cpu()
 with tempfile.TemporaryDirectory()as tmp:
    d=Path(tmp);run.build(d);compile89(d)
    q=''.join(source())
    mark='  if(!signatures.insert'
    assert q.count(mark)==1
    q=q.replace(mark,certificate+mark)
    sp.run(['g++','-march=native','-O3','-std=c++20','-I',P,'-x','c++','-','-o',d/'flat'],input=q.encode(),check=True)
    for n in ns:
       for a in targets(n):
          assert work(d,n,a,argparse.Namespace(record=False,cpu=0))
 print('CPU',cpu()-start, 'peak KiB',resource.getrusage(-1).ru_maxrss,flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 main(list(map(int,sys.argv[1:]))or list(range(1,8)))
