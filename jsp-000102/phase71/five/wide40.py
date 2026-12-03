from project import *
def source():
    s=(D/'width.cpp').read_text()
    s=s.replace('tot=hist[t];auto opts=pre', 'tot=hist[t];int limit=t-111;auto opts=pre')
    s=s.replace('>24)continue','>limit)continue')
    s='#include <bit>\n'+s
    s=s.replace('#include "joint.hpp"','#include "joint.hpp"\n#include "correlate.hpp"')
    s=s.replace('squareInit();init();','squareInit();priceInit();init();')
    s=s.replace('gd.limit=','if(!check(gd.b,gd.c,e,holes,64-k))continue;\n                 gd.limit=')
    return s
def header():
    q=(S/'quota.cpp').read_text()
    q=q[q.index("using M="):].rsplit(" int n;if(scanf",1)[0]
    return q.replace("int main()", "int open()").replace("111,112};","111,112,112};")+'return 0;}\n'
if __name__=='__main__':print(source())
