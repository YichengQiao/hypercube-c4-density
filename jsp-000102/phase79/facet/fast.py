from run import *
def build(d,b):
    inc=os.environ.get('CUDA_INC','/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    c=(b/'scan.cpp').read_text().replace('#include "common.hpp"',(D/'narrow.h').read_text()).replace('Data b(argv[1]);','Data b=readn(argv[1]);')
    h=(b/'gpu.hpp').read_text()
    a=h.index('    for(U i=0;i<t.size()')
    z=h.index('    if(!blk.size())')
    h=h[:a]+'''    map<int, vector<int>>v;
    int n=0;
    for(U i=0;i<t.size();i++)if(t[i].cap>=0){
      v[t[i].lo].push_back(i);n+=(t[i].hi-t[i].lo+2047)/2048;
    }
    blk.reserve(n);
    for(auto&[lo,ids]:v){
       int h=t[ids[0]].hi;
       for(int start=lo;start<h;start+=65536)for(U i:ids){
         assert(t[i].hi==h);
         for(int j=start;j<min(h,start+65536);j+=2048)blk.push_back({i,U(j)});
       }
    }
    assert(blk.size()==n);
'''+h[z:]
    h=h.replace('struct Filter{','struct Filter{\n double physical=0;')
    h=h.replace('check(cuMemsetD32(hist.p','auto tr=chrono::steady_clock::now();check(cuMemsetD32(hist.p')
    h=h.replace('check(cuCtxSynchronize());','check(cuCtxSynchronize());physical+=chrono::duration<double>(chrono::steady_clock::now()-tr).count();')
    c=c.replace('#include "gpu.hpp"',h)
    c=c.replace('cerr<<id<<" "', 'ofstream(string(argv[1])+".time",std::ios::app)<<id<<" "<<dev.physical<<endl;cerr<<id<<" "')
    (d/'transpose.cpp').write_text(c)
    subprocess.run(['g++','-std=c++20','-DGPU','-O3','-march=native','-I'+str(b),'-I'+inc,str(d/'transpose.cpp'),'-L/usr/lib/wsl/lib','-lcuda','-o',str(d/'transpose-new')],check=True)
    (d/'transpose-new').replace(d/'transpose')
if __name__=='__main__':build(*map(Path,sys.argv[1:3]))
