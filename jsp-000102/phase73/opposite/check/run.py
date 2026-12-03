"""Replay or import mixed placement windows with individually locked inputs."""
from inputs import *
import argparse,subprocess,re,resource
def main(o):
    d=o.directory.resolve()
    lock=load(D/'inputs.json')['checked']
    for v in (str(o.id),'s'+str(o.id),'132','130b'):
        assert digest(d/v)==lock['hash'][v]
    n,m=lock['cases'][o.id]
    assert 0<=o.lo<o.hi<=m
    path=D/f'w{o.id}-{o.lo}-{o.hi}.json'
    if not o.import_log:
        assert o.binary and o.ptx
        ref=o.ref or '/dev/null'
        v=subprocess.run(['/usr/bin/time',o.binary.resolve(),o.ptx.resolve(),str(o.id),ref,str(o.lo),str(o.hi),str(o.batch)],
                          cwd=d,capture_output=True,text=True,check=True)
        raw,times=v.stdout,v.stderr
    else:
        assert o.time
        raw=o.import_log.read_text();times=o.time.read_text()
    stats=[list(map(int,s.split()))for s in raw.splitlines()]
    if o.ref:
        expected={int(s.split()[0]):list(map(int,s.split()))for s in (d/o.ref).read_text().splitlines()}
        for r in stats:
            old=expected[r[0]]
            assert all(r[i]==old[i]for i in range(17)if i not in (5,8,11)),r
    assert [r[0]for r in stats]==list(range(o.lo,o.hi))
    for r in stats:
        assert r[1]==n and len(r) in (18,19)
        assert r[4]==2*n*r[2] and r[7]==2*n*r[3]
        assert r[13]>=r[14]>=r[15]>=r[17]>=r[16]
    info=dict(id=o.id,start=o.lo,stop=o.hi,rows=stats,totals=list(map(sum,zip(*stats)))[4:])
    note=dict(checked=info,time=times.splitlines()[-2:],unresolved=[v for v in times.splitlines()if v.startswith('OPEN ')],
              compared_reference=o.ref,input_sha=digest(D/'inputs.json'))
    assert len(note['unresolved'])==info['totals'][12]
    if o.record:path.write_text(json.dumps(note,indent=1)+'\n')
    old=load(path)['checked']
    if (o.id,o.lo,o.hi)==(2,58,66) and not o.import_log:
        second=load(D/'repeat.json')
        assert second['first_receipt_sha']==digest(path)
        assert [r[:18]for r in second['checked']['rows']]==old['rows']
        old=second['checked']
    assert len(old['rows'])==len(stats)
    for x,y in zip(stats,old['rows']):assert x[:len(y)]==y
    print(info['totals']);print(note['time'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    for x in ['id','lo','hi']:p.add_argument(x,type=int)
    p.add_argument('--ref')
    for x in ['import-log','time','ptx','binary']:p.add_argument('--'+x,type=Path)
    p.add_argument('--batch',type=int,default=128)
    p.add_argument('--record',action='store_true')
    main(p.parse_args())
