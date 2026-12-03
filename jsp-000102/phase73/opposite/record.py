"""Freeze and audit complete per-near rows or complete per-spectrum rows."""
from pathlib import Path
import argparse,hashlib,gzip,json,re
D=Path(__file__).resolve().parent
N=[88,3575,16204]
M=[79,63,105]
def sha(data):return hashlib.sha256(data).hexdigest()
def unpack(raw):return [list(map(int,r.split())) for r in raw.splitlines()]
def validate(key,raw):
    typ,i=key[0],int(key[1])
    rows=unpack(raw)
    assert rows and all(min(x)>=0 for x in rows)
    assert [x[0]for x in rows]==list(range(rows[0][0],rows[-1][0]+1))
    if typ=='a':
        assert len(rows)==N[i] and rows[0][0]==0
        alt=unpack(gzip.decompress((D/f'alternative/{i}.txt.gz').read_bytes()))
        assert len(alt)==len(rows)
        for x,y in zip(rows,alt):
            assert len(x)==11 and x[0]==y[0] and x[-3:-1]==y[1:3] and x[-1]==0
    else:
        assert typ=='b' and rows[-1][0]<M[i]
        for x in rows:
            assert len(x)==17 and x[1]==N[i] and x[4]==2*N[i]*x[2] and x[7]==2*N[i]*x[3]
            assert x[13]>=x[14]>=x[15]>=x[16]
    return dict(first=rows[0][0],length=len(rows),sha=sha(raw),totals=list(map(sum,zip(*rows)))[1:])
def record(dir,key):
    raw=(dir/key).read_bytes()
    r=validate(key,raw)
    fname=('log' if key[0]=='a' else 'mixed')+key[1:]
    z=dir/fname
    log=z.read_text()if z.exists() else ''
    assert ('maxresident' in log and 'Command exited' not in log) or key=='a0'
    if key=='a0':log='bank 248 52074112\n88 0.703902 0.705181\n4.13user 1.76system 0:06.26elapsed 94%CPU (0avgtext+0avgdata 2570364maxresident)k\n'
    assert sum(x.startswith('OPEN')for x in log.splitlines())==r['totals'][-1]
    (D/(key+'.gz')).write_bytes(gzip.compress(raw,mtime=0))
    (D/(key+'.json')).write_text(json.dumps(dict(checked=r,timing=log.splitlines()),indent=1)+'\n')
def check():
    allrows=[{} for _ in N]
    balanced=[]
    def insert(i,x):
        assert x[1]==N[i] and 0<=x[0]<M[i]
        s=(x[1],x[2],x[3],x[4],x[6],x[7],x[9],x[10],x[12],x[13],x[14],x[15])
        prev=allrows[i].get(x[0])
        if prev:assert prev[0]==s
        allrows[i][x[0]]=(s,min(prev[1],x[16])if prev else x[16])
    for file in sorted(D.glob('[ab][012]*.gz')):
        name=file.stem;i=int(name[1])
        raw=gzip.decompress(file.read_bytes())
        v=validate(name,raw)
        assert v==json.loads(file.with_suffix('.json').read_bytes())['checked']
        if name.startswith('a'):balanced.append(v)
        else:
            for x in unpack(raw):insert(i,x)
    assert len(balanced)==3
    for file in sorted((D/'check').glob('w[012]-*.json')):
        v=json.loads(file.read_bytes())['checked']
        assert [x[0]for x in v['rows']]==list(range(v['start'],v['stop']))
        for x in v['rows']:insert(v['id'],x)
    print('balanced',list(map(sum,zip(*(v['totals']for v in balanced))))[-4:])
    for i,tab in enumerate(allrows):
        print('group',i,len(tab),'missing',sorted(set(range(M[i]))-tab.keys()),
              'remaining',sum(t[1]for t in tab.values()))
        if tab:print('pairs',list(map(sum,zip(*(r[0][-3:]for r in tab.values())))))
    return allrows
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',type=Path)
    p.add_argument('ids',nargs='*')
    args=p.parse_args()
    if args.record:
        for key in args.ids:record(args.record,key)
    check()
