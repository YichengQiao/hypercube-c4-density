"""Check every translated singleton edge and each packed population predicate."""
from search import *
import tight
def extract(s):
 def block(x,y):
    i=s.index(x)
    return s[i:s.index(y,i)]
 return (s[:s.index(' gr.resize(2);')] +
  block(' static __m256i image','int used=')+
  block('  auto allow=[]','  for(auto N:small)')+
  r'''
  int moves=0, tests=0;
  for(int a=0;a<5;a++)for(int x=0;x<32;x++)if(!(x>>a&1)){
    G N{};N[a]=1u<<((x%(1<<a)) + ((x>>(a+1))<<a));
    V r{0,1,2,3,4};
    int k=0;
    do{
   '''+block('      Graph ground,images','      bool ready=false;')+
  r'''
     shift(ground,images);
     for(int t=0;t<32;t++){
       // Map the two endpoints directly, in ordinary 5-bit coordinates.
       auto endpoint=[&](int x){int z=t;for(int b=0;b<5;b++)z^=((x>>b)&1)<<r[b];return z;};
       int i=endpoint(x), j=endpoint(x^(1<<a));
       if(popcount(unsigned(i))%2)swap(i,j);
       Graph check{};check[i%16]=1<<(j%16);
       int id=t%16 + 16*(popcount(unsigned(t))%2);
       assert(xx(id)==t && check==images[id]);++moves;
     }
     k+=32;
    }while(next_permutation(r.begin(),r.end()-1));
  }
  for(int n=0;n<=16;n++)for(unsigned k=0;k<65536;k++){
    uint16_t t[16];
    for(int j=0;j<16;j++)t[j]=k+711*j;
    auto u=_mm256_loadu_si256((__m256i*)t);
    U bits=_pext_u32(allow(u,n),0x55555555);
    for(int j=0;j<16;j++){
     assert(bool(bits>>j&1)==(popcount(t[j])>=16-n));++tests;
    }
  }
  cout<<moves<<" "<<tests<<endl;
}
''').encode()
def main(d):
 t=cpu()
 src=extract(source().decode())
 assert extract(tight.source().decode())==src
 old.compile(d,src)
 a,b=map(int,sp.check_output([d/'scan']).split())
 assert a==80*768 and b==17*65536*16
 check=dict(source=digest(src),edges=a,comparisons=b)
 f=HERE4/'vector.json'
 z=dict(checked=check,cpu=cpu()-t)
 if '--record'in sys.argv:f.write_text(json.dumps(z,indent=1)+'\n')
 else:assert json.loads(f.read_text())['checked']==check
 print(z)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
