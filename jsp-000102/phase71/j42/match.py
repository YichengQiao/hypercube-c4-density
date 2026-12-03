"""Project either shore onto its adjacent two ordinary sheets, and align quotas."""
import argparse,collections,gzip,json,subprocess,tempfile
from pathlib import Path
from coordinates import far
from batches import D,sha,cases,cpu

def data(stop):
    rows={i:(h,q) for i,_,h,q in cases(42)}
    sides=collections.defaultdict(list)
    for j in range(stop):
        here=json.loads(gzip.decompress((D/f'b{j}.json.gz').read_bytes()))['checked']
        for i,entries,_ in here:
            h,q=rows[i]
            for e in entries:
                w=int(e,16)
                vec=tuple((w>>(16*d))&65535 for d in range(10))
                sides[tuple(q[:5])+vec].append((i,h))
    back=collections.defaultdict(list)
    for r in far():
        back[tuple(r[:20])].append(r[20:])
    return sides,back

def run(stop,record,audit=False):
    start=cpu()
    sides,back=data(stop)
    src=' '.join(map(str,[len(sides),len(back)]))+'\n'
    src+=''.join(' '.join(map(str,row))+'\n'for row in [*sides,*back])
    print(len(sides),len(back),flush=True)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'match'
        code=D/('audit.cpp' if audit else 'match.cpp')
        subprocess.run(['g++','-O3','-march=native','-std=c++20',code,'-o',exe],capture_output=True,check=True)
        r=subprocess.run([exe],input=src,capture_output=True,check=True,text=True)
    print(r.stderr,round(cpu()-start,2),flush=True)
    ok=[list(map(int,line.split()))for line in r.stdout.splitlines()]
    checked=dict(input=sha(src.encode()),stats=list(map(int,r.stderr.split())),survivors=ok)
    dest=D/'match.json.gz'
    if stop==12:
        if audit:
            old=json.loads(gzip.decompress(dest.read_bytes()))['checked']
            assert old['input']==sha(src.encode())
            assert int(r.stderr)==old['stats'][0]
            assert sorted(ok)==sorted(old['survivors'])
            print('every alignment accounted for with greedy matchings',len(ok))
            return
        if record:
            dest.write_bytes(gzip.compress(json.dumps(dict(checked=checked,cpu_s=round(cpu()-start,3))).encode(),mtime=0))
        assert checked==json.loads(gzip.decompress(dest.read_bytes()))['checked']

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--stop',type=int,default=12)
    p.add_argument('--record',action='store_true')
    p.add_argument('--audit',action='store_true')
    args=p.parse_args()
    run(args.stop,args.record,args.audit)
