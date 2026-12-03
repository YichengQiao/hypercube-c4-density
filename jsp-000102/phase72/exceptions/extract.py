"""Export precisely the three unresolved primary matching-board placements."""
import json,subprocess,gzip,itertools,tempfile,sys,hashlib,time,resource,argparse
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN);return c.ru_utime+c.ru_stime+time.process_time()
def rotback(words):
    out=[]
    for d,w in enumerate(words):
        e=0
        for x in range(64):
            if x.bit_count()%2 and (w>>(x%32))&1:
                u=x%2**d+(x>>(d+1))*2**d
                e|=1<<u
        out.append(e)
    return out
def run(o):
    t=cpu()
    src=D.parent/'bulk';out=D/'boards.json'
    if o.src:
        with o.src.open('rb')as f:rows=[list(map(int,b.split()))for b in itertools.islice(f,650718,650720)]
    else:rows=json.loads(out.read_text())['checked']['rows']
    bankpath=J/'phase64/census/atlas132.json.gz'
    bb=json.loads(gzip.decompress(bankpath.read_bytes()))['graphs']
    bank=''.join(' '.join(map(str,r[:7]))+'\n'for r in bb)
    engine=(D.parent/'repeat/engine.hpp').read_text().replace('failed++;',
        'failed++;std::cerr<<"bad";for(auto s:{x,y})for(auto v:s.graph)cerr<<" "<<v;cerr<<endl;')
    header=(src/'common.hpp').read_text().replace('#include "../repeat/engine.hpp"',engine)
    scan=(src/'scan.cpp').read_text().replace('#include "common.hpp"',header)
    data=[]
    with tempfile.TemporaryDirectory()as td:
        p=Path(td);(p/'bank').write_text(bank)
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',p/'go'],input=scan.encode(),check=True)
        for r,id in zip(rows,(650718,650719)):
            s=subprocess.run([p/'go',p/'bank','1','none'],input=(' '.join(map(str,r))+'\n').encode(),capture_output=True,check=True)
            a=[]
            for line in s.stderr.decode().splitlines():
                if not line.startswith('bad '):continue
                w=list(map(int,line.split()[1:]))
                assert len(w)==12
                a.append(dict(row=id,far=[rotback(w[:6]),rotback(w[6:])]))
            assert len(a)==int(s.stdout.split()[-1])
            data.extend(a)
    assert len(data)==3
    ck=dict(rows=rows,boards=data,sha_scan=sha(scan.encode()),sha_bank=sha(bank.encode()))
    if o.record:out.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-t),indent=2)+'\n')
    else:assert json.loads(out.read_text())['checked']==ck
    print(data,cpu()-t)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--src',type=Path);p.add_argument('--record',action='store_true')
    run(p.parse_args())
