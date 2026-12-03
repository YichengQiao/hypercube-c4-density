"""For each physical near Q5 section, check whether it occurs on any 131/132-edge Q6."""
import argparse,collections,gzip,json,subprocess,tempfile
from pathlib import Path
from price import near_faces,geometry,P,J
from slices import section
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args()
    ds=[(ds,b) for n,es,ds,b in geometry()[1] if n==6 and ds[-1]==7 and es]
    data=sorted({section(M,d,b) for M in near_faces() for d,b in ds})
    rows=[(n,*r[:6]) for n in (131,132) for r in json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']]
    src=f'{len(data)}\n'+''.join(f'{m%(1<<64)} {m>>64}\n' for m in data)+str(len(rows))+'\n'+''.join(' '.join(map(str,q))+'\n' for q in rows)
    with tempfile.TemporaryDirectory() as loc:
        exe=Path(loc)/'idx';subprocess.run(['g++','-O3','-std=c++20',P/'high.cpp','-o',exe],check=True)
        z=list(map(int,subprocess.check_output([exe],input=src,text=True).splitlines()))
    assert len(z)==len(data)
    out=json.dumps(list(zip(data,z)),separators=(',',':')).encode();f=P/'high.json.gz'
    if a.record:f.write_bytes(gzip.compress(out,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==out
    print('five-cube conditional ceilings',collections.Counter(z))
if __name__=='__main__':main()
