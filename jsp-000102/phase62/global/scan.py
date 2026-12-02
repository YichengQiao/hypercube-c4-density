"""Extract all high-scoring labelled local patterns using the pinned four-face oracle."""
import argparse, gzip, hashlib, subprocess, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
INPUT=J.parent/'sources/upper683'
def plus(text,old,new):
    assert text.count(old)==1,old
    return text.replace(old,new)
def tables(record=False,source=INPUT):
    for name,expected in [('independent_q4.cpp','df2cc05dd8f96ef7d9497d57ee01106e8cb4eed10dff173749a16f48f2b53211'),
        ('oracle_matrices.txt','1a909bcc59b9ff22c679fc0d2c0ffed6e6a145e83688053793319e746feee372'),
        ('oracle_linear.txt','1c2c16f76a493f9b171a145d7748b7993b1e092a5716524f43f9d6ef03c02506')]:
        assert hashlib.sha256((source/name).read_bytes()).hexdigest()==expected
    code=(source/'independent_q4.cpp').read_bytes()
    t=code.decode()
    t=plus(t,' I maximum=',"""
 std::vector<std::pair<U,L>> cheap; std::array<long long,16> bins{};
 I maximum=""")
    t=plus(t,'if(z>maximum){maximum=z;',"""
 int point=0; for (I neg=-1; point<15 && z<neg; ++point,neg*=10) {}
 ++bins[point]; if(z>=-10000000000LL)cheap.push_back({mask,narrow(z)});
 if(z>maximum){maximum=z;""")
    t=plus(t,'std::cout<<"PROCESSED_PAIR_ORBITS "','for(size_t i=0;i<bins.size();++i)std::cout<<"BIN "<<i<<" "<<bins[i]<<"\\n"; for(auto [m,z]:cheap)std::cout<<"C "<<m<<" "<<z<<"\\n"; std::cout<<"PROCESSED_PAIR_ORBITS "')
    with tempfile.TemporaryDirectory() as d:
        d=Path(d); (d/'query.cpp').write_text(t)
        subprocess.run(['g++','-O3','-std=c++17',d/'query.cpp','-o',d/'query'],check=True)
        with open(d/'out','w') as out:
            subprocess.run([d/'query',source/'oracle_matrices.txt','--linear',source/'oracle_linear.txt'],stdout=out,check=True)
        raw=(d/'out').read_bytes()
    assert b'LEGAL_MARKED_COMPLETIONS 13150453' in raw
    print([l for l in raw.splitlines() if l.startswith(b'BIN')])
    rows=b'\n'.join(line[2:] for line in raw.splitlines() if line.startswith(b'C '))+b'\n'
    print('high marked states',rows.count(b'\n'), 'size', len(rows))
    dest=HERE/'local.txt.gz'
    if record:dest.write_bytes(gzip.compress(rows,mtime=0))
    else:assert gzip.decompress(dest.read_bytes())==rows
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--oracle-dir',type=Path,default=INPUT,help='directory containing the three pinned upstream inputs')
    a=p.parse_args();tables(a.record,a.oracle_dir.resolve())
