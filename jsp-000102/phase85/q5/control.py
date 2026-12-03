from local import *
from tempfile import TemporaryDirectory
def run():
 s=(D/'seal.inc').read_text().replace('{-85,-38,-40}','{-a,-b0,-b1}').replace(
  'return check(check,{});','array<U,8> init;init.fill(~65537u);return check(check,init);')
 with TemporaryDirectory()as t:
    p=Path(t);(p/'ctrl.inc').write_text(s)
    src='#define main oldmain\n#include "rectangle.cpp"\n#undef main\n'+(D/'control.cpp').read_text()
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-I'+str(p),'-I'+str(A),'-','-o',p/'v'],input=src.encode(),check=True)
    answer=sp.check_output([p/'v']).decode().strip()
    print(answer)
    s,n,m=map(int,answer.split());assert s==32768 and n+m==28800 and n*m>0
if __name__=='__main__':run()
