"""Rebuild physical triples independently, then check each quotient map by endpoints."""
import gzip,json,hashlib,itertools,tempfile,sys,resource,time,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def edges(row,off):
    result=set()
    for j in range(5):
        slots=[x for x in range(32)if not (x>>j)&1]
        for t,x in enumerate(slots):
            if row[off+j]>>t&1:result.add((x,x+2**j))
    return result
def run():
    start=cpu();atlas=[]
    for n in (132,131):
        fp=J/f'phase64/census/atlas{n}.json.gz'
        for row in json.loads(gzip.decompress(fp.read_bytes()))['graphs']:
            atlas.append(' '.join(map(str,[n,*row[:6]])))
    with tempfile.TemporaryDirectory()as temp:
        prog=Path(temp)/'vertices'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'vertices.cpp','-o',prog],check=True)
        p=subprocess.run([prog],capture_output=True,check=True,input='\n'.join(atlas).encode())
    source=json.loads((D/'boards.json').read_bytes())['checked']
    rows=[list(map(int,r.split()))for r in p.stdout.splitlines()]
    assert rows==source['triples']
    for r,(j,axes,t,c,d)in zip(rows,source['maps'],strict=True):
        assert j in source['reps'] and sorted(axes)==list(range(5)) and c in(0,1) and d in(0,1) and 0<=t<32
        q=rows[j]
        def move(v):return t^sum(1<<b for i,b in enumerate(axes)if v>>i&1)
        for i in (0,1):
            assert sum(1<<move(v)for v in range(32)if r[i]>>v&1)==q[i^c]
            for z in (0,1):
                got={tuple(sorted((move(x),move(y))))for x,y in edges(r,12+10*i+5*z)}
                assert got==edges(q,12+10*(i^c)+5*(z^d))
        for i,b in enumerate(axes):
            assert sum(k.bit_count()for k in r[i+2::5])==sum(k.bit_count()for k in q[b+2::5])
    ck=dict(triples=len(rows),reps=len(source['reps']),checks=p.stderr.decode().strip(),
            sha=hashlib.sha256(p.stdout).hexdigest())
    f=D/'audit.json';secs=round(cpu()-start,3)
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=ck,cpu_s=secs),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==ck
    print(ck,secs)
if __name__=='__main__':run()
