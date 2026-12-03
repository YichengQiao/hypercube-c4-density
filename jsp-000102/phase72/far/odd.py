"""Project all-odd directional quotas of a 52+246 seven-cube."""
from profiles import *
import subprocess,tempfile,sys,hashlib
S=J/'phase69/middle'
sys.path.insert(0,str(S))
from scan import cpu,inputs
def spectra():
    return [r for r in combinations_with_replacement([39,41,43],6)
             if sum(r)==246 and sum(r[-4:])<=168]
def prepare(path):
    typ=(S/'scan.cpp').read_text().replace('247','246').replace('1235','1230')
    a='placements++;if(counts)continue;'
    b=a+'''
                if(C==205&&k==6){
                  bool ok=true;
                  for(M c:{0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff})
                    if(std::popcount(c&lower)+std::popcount(c&hi.h)!=6){ok=false;break;}
                  if(!ok)continue;
                }
    '''
    assert a in typ
    (path/'scan.cpp').write_text(typ.replace(a,b))
    high,_,_,caps,_=inputs()
    start=caps.read_text().strip()
    head=[start]+[str(len(high[n]))+' '+' '.join(map(str,high[n]))for n in (131,132)]
    for z in (39,41):
        spec=[s for s in spectra() if s[0]==z]
        inp=head+[str(len(spec))]+[' '.join(map(str,s)) for s in spec]
        (path/f'{z}.in').write_text('\n'.join(inp)+'\n')
    (path/'quota.cpp').write_bytes((S/'quota.cpp').read_bytes())
    inp=[start]
    for n in (131,132):
        book=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        variants=set()
        for row in book:
            e=[w.bit_count() for w in row[:6]]
            for i,v in enumerate(e):
                if v>=24:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        inp.append(str(len(variants)));inp.extend(' '.join(map(str,r)) for r in sorted(variants))
    (path/'quota.in').write_text('\n'.join(inp)+'\n')
    for n in ['scan','quota']:
        subprocess.run(['g++','-O3','-std=c++20','-march=native',path/(n+'.cpp'),'-o',path/n],check=True)
if __name__=='__main__':prepare(Path(sys.argv[1]))
