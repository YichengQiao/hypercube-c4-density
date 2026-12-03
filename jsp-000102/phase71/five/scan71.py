from data import J,far
from pathlib import Path
import sys,subprocess,tempfile,gzip,json
S=J/'phase69/middle'
sys.path.insert(0,str(S))
from scan import inputs,cpu
def spectra():
    out=set()
    for r in far():
        z=85-sum(w.bit_count()for w in r[-2:])
        s=sorted(85-sum(w.bit_count()for w in r[i:20:5])for i in range(5))
        if sum(sorted([z]+s)[-4:])<=168:out.add((z,*s))
    return sorted(out)
def prepare(path):
    typ=(S/'scan.cpp').read_text().replace('247','246').replace('1235','1230').replace('k=4;k<=8;k++','k=5;k<=7;k+=2').replace('k=4;k<=6;k++','k=5;k<=5;k++')
    (path/'scan.cpp').write_text(typ)
    high,_,_,caps,_=inputs()
    start=caps.read_text().strip()
    head=[start]+[str(len(high[n]))+' '+' '.join(map(str,high[n]))for n in (131,132)]
    for z in range(38,42):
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
