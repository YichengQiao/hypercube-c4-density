from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'filters'))
from small import *
import resource
def prepare(t):
    build(t);mk(t);fieldmake(t)
    (t/'switch').rename(t/'reference')
    return compile(t)
def compile(t):
    s='#include <cstdint>\n'+(t/'switch.cpp').read_text()
    s=s.replace('State(Shape s):s(s){','State(Shape s, const State* prior=nullptr,int exchanged=0):s(s){')
    s=s.replace('State b(t);','State b(t,&a,star);')
    # The new degree table dominates the earlier one (verified on the
    # sample). Dropping a necessary test is always safe.
    l=s.index('   for(int z=all;z;z&=z-1){')
    s=s[:l]+s[s.index('++counted[0];',l):]
    mark='for(int m=(-deletable)&deletable;'
    s=s.replace(mark,'''uint64_t valid[512]={};
    if(prior)for(auto r:prior->kept){
        int i=r.mask&~exchanged;valid[i>>6]|=1ull<<(i&63);
    }
    '''+mark)
    s=s.replace('bool ok=true; for(int a=m;', '''int fixed=m&~exchanged;
   if(prior && !(valid[fixed>>6]>>(fixed&63)&1))continue;
   bool ok=true; for(int a=m;''')
    # Generate each multiply touched face once, at its first edit.
    s=s.replace('for(int j=0;j<16384;j++) if(pc(f[j])>=2)',
      'for(int i=0;i<15;i++)for(int j:squares[s[i]])if(pc(f[j])>=2&&!(f[j]&((1<<i)-1)))')
    (t/'quickmark.cpp').write_text(s)
    sp.run(['g++','-march=native','-std=c++20','-O3','-I',str(P),str(t/'quickmark.cpp'),'-o',str(t/'switch')],check=True)
    return t
def control(t):
    st=geo.cpu()
    vals=json.load(gzip.open(P/'sample.gz'))
    p=json.loads((P/'pilot.json').read_bytes())['checked']
    out={}
    for a,(n,r,trace,b) in vals.items():
        q=sp.check_output([t/'switch','roles'],input=b.encode())
        assert digest(q)==p[a][6][4]
        out[a]=digest(q)
    print('matches',geo.cpu()-st,flush=True)
    return [out,geo.cpu()-st]
if __name__=='__main__':
    t=Path(sys.argv[1]);t.mkdir(exist_ok=True)
    st=geo.cpu();prepare(t);print('build CPU',geo.cpu()-st)
    control(t)
