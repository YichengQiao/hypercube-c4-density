"""Score given physical Q4 masks with the original stage-16 wide integer price oracle."""
import sys,tempfile,subprocess,json,struct
from pathlib import Path
H=Path(__file__).resolve().parent;J=H.parents[1]
sys.path.insert(0,str(J/'phase15/tangents'))
from flex_price import BASE,exact,read
from price_flags import minorant
def run(words):
    degree=read(J/'phase15/tangents/flex-degree.json');a,m,*_=minorant(read(J/'phase15/tangents/flex-profiles.json'),degree)
    prev=read(J/'phase13/structure/joint.json');flex=read(J/'phase15/tangents/flex-witness.json')
    fees,*_=exact.joint.table(J/'phase12/faceprice/lp-witness.json')
    ec=[[r[0],r[1],*z,r[-1]] for r,z in zip(prev['cubic'],flex['vectors'][:59],strict=True)]
    vc=[[r[0],*z] for r,z in zip(prev['vertex'],flex['vectors'][59:],strict=True)]
    assert (a.denominator,m.denominator)==(1,5)
    src=(BASE/'exact_scan.cpp').read_text()
    for x,y in [('const Wide unit=Wide(1)<<56','const Wide unit=Wide(1)<<24'),
                ('std::array<i64,1024>','std::array<Wide,1024>'),('std::array<i64,256>','std::array<Wide,256>'),
                ('i64 charge=0','Wide charge=0'),('v>=-128 && v<=128','v>=-8388608 && v<=8388608'),
                ('+=2*weight*z[','+=Wide(2)*weight*z['),('+=weight*z[canonical','+=Wide(weight)*z[canonical'),
                ('        ++n;','        Wide v=5*cost-integer("'+str(5*a.numerator)+'")-Wide(e)*integer("'+str(m.numerator)+'"); assert(v>=0); std::cout<<"R "<<h<<" "<<dec(v)<<"\\n"; ++n;'),
                ('n==3212821','n=='+str(len(words)))]:
        assert src.count(x)==(2 if x.startswith('v>=-128') else 1)
        src=src.replace(x,y)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);(d/'oracle.cpp').write_text(src);(d/'mask').write_bytes(b''.join(struct.pack('<I',w) for w in words))
        (d/'prices').write_text('\n'.join('x' if f is None else str(f) for f in fees))
        cfg=[degree,[0],[len(ec)],*ec,[len(vc)],*vc];(d/'cfg').write_text('\n'.join(' '.join(map(str,r)) for r in cfg))
        subprocess.run(['g++','-O3','-std=c++20',d/'oracle.cpp','-o',d/'oracle'],check=True)
        out=subprocess.check_output([d/'oracle',d/'mask',d/'prices',d/'cfg'],text=True)
    return {int(s.split()[1]):int(s.split()[2]) for s in out.splitlines() if s.startswith('R ')}
if __name__=='__main__':
    words=list(map(int,sys.stdin.read().split()));result=run(words);assert set(result)==set(words)
    for w in words:print(w,result[w])

