"""Independently compare a full second 58..65 run, including retry classification."""
from inputs import *
def check(src,times,record):
    old=load(D/'w2-58-66.json')['checked']['rows']
    rows=[list(map(int,s.split()))for s in src.read_text().splitlines()]
    assert len(rows)==8 and all(len(r)==19 and r[16]==0 and r[18]<=r[17]for r in rows)
    assert [r[:18]for r in rows]==old
    status=times.read_text().splitlines()
    assert not any(x.startswith('OPEN')or x.startswith('Command')for x in status)
    ck=dict(id=2,start=58,stop=66,rows=rows,totals=list(map(sum,zip(*rows)))[4:])
    info=dict(checked=ck,time=status[-2:],first_receipt_sha=digest(D/'w2-58-66.json'))
    path=D/'repeat.json'
    if record:path.write_text(json.dumps(info,indent=1)+'\n')
    assert load(path)['checked']==ck
    print(ck['totals'],info['time'])
if __name__=='__main__':check(Path(sys.argv[1]),Path(sys.argv[2]),'--record'in sys.argv)
