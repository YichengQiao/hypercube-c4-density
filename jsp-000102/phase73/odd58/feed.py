from run import *
def feed(o):
    t=cpu(); source=json.loads((D/'emit1.json').read_text())['checked']
    with o.stream.open('rb')as f:assert hashlib.file_digest(f,'sha256').hexdigest()==source['stream_sha']
    deck=json.loads(gzip.decompress((D.parent/'split58/cards.json.gz').read_bytes()))['checked']
    inp=(str(len(deck))+'\n'+''.join(' '.join(map(str,r[:6]))+'\n'for r in deck)).encode()
    with tempfile.TemporaryDirectory()as tmp:
        p=o.work or Path(tmp)
        if not(p/'feed').exists():
            subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'feed.cpp','-o',p/'feed'],check=True)
            (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
        cmd=[p/'feed',p/'bank',o.stream,str(o.every if o.export else 0),str(o.offset)]+([o.rows]if o.rows else [])
        with (o.export or p/'tmp').open('wb')as f:
            r=subprocess.run(cmd,input=inp,stdout=f,stderr=subprocess.PIPE,check=True)
    allrows=[list(map(int,x.split()))for x in r.stderr.splitlines()]
    rows=allrows[4:]
    assert allrows[0]==[source['totals'][10],source['totals'][6]]
    assert [i for i,*_ in rows]==list(range(len(deck)))
    assert sum(v[1]for v in rows)==source['totals'][6] and sum(v[2]for v in rows)==source['totals'][7]
    fast=json.loads((D.parent/'split58/pilot.json').read_text())['checked']['1919212121']['sample']
    assert len(fast)==20
    for i,n,x,y in fast:assert rows[i]==[i,x,y]
    ck=dict(results=allrows[:4],low=digestrows(rows))
    dest=D/'feed.json'
    if o.record:dest.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-t),indent=2)+'\n')
    else:assert ck==json.loads(dest.read_text())['checked']
    print(allrows[0],len(rows),cpu()-t)
def digestrows(r):return hashlib.sha256(json.dumps(r).encode()).hexdigest()
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('stream',type=Path);a.add_argument('--work',type=Path);a.add_argument('--export',type=Path)
    a.add_argument('--every',type=int,default=1);a.add_argument('--offset',type=int,default=0)
    a.add_argument('--rows',type=Path);a.add_argument('--record',action='store_true')
    feed(a.parse_args())
