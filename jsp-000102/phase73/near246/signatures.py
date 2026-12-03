from scan13 import *
from collections import Counter
from itertools import permutations,combinations_with_replacement
def domain():
    types,_=stats();quotas=specs();out=set()
    for a,b in combinations_with_replacement(types,2):
        for v in set(permutations(b)):
            s=tuple(sorted(85-x-y for x,y in zip(a,v)))
            if s in quotas:out.add(min(tuple(sorted(32*x+y for x,y in zip(a,v))),tuple(sorted(32*x+y for x,y in zip(v,a)))))
    return sorted(out)
def main(o):
    start=cpu();P=domain()
    with tempfile.TemporaryDirectory()as tmp:
        p=o.work or Path(tmp)
        if not (p/'sig').exists():
            subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'signatures.cpp','-o',p/'sig'],check=True)
        (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
        stdout=subprocess.check_output([p/'sig',p/'bank',str(o.limit)],input=''.join(' '.join(map(str,v))+'\n'for v in P).encode(),timeout=30)
    rows=[list(map(int,l.split()))for l in stdout.splitlines()]
    assert [tuple(v[:6])for v in rows]==P
    out=Counter()
    for v in rows:
        m=min(85-x//32-x%32 for x in v[:6]);a,b,c=v[6:9]
        assert a>=b>0 and (c or sum(v[10::2])==b)
        out[m,'+'if c else ('-'if a==b else '?')]+=1
    print(len(rows),out,sum(v[7]for v in rows),cpu()-start)
    path=D/('sig%d.json.gz'%o.limit)
    if o.record:path.write_bytes(gzip.compress(json.dumps(dict(checked=rows,cpu_s=cpu()-start)).encode(),mtime=0))
    else:assert rows==json.loads(gzip.decompress(path.read_bytes()))['checked']
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--limit',type=int,default=100000);a.add_argument('--record',action='store_true');a.add_argument('--work',type=Path)
    main(a.parse_args())
