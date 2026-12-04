from twenty import sp,P,sys
def code():
    s=(P/'search.cpp').read_text().replace('s<8','s<6').replace('s+d>=11','s+d>=9').replace('2:!d','2:2*!d').replace('prep.run(e,f)','prep.power=s+d;prep.run(e,f)')
    z=(P/'inspect.hpp').read_text()
    z=z[:z.index(' bool on(Links')] + (P/'exception.inc').read_text() + z[z.index(' void run(const'):]
    z=z.replace('num[f]>3','num[f]>2')
    return s.replace('#include "inspect.hpp"',z)
def build(out):
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,'-I',P.parent/'optimal','-x','c++','-','-o',out],input=code().encode(),check=True)
if __name__=='__main__':build(sys.argv[1])
