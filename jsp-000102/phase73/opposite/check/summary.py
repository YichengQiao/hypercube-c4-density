"""CPU-only ledger consistency check, no candidate search."""
from inputs import *
def check(full):
    records=[{}for i in range(3)]
    lock=load(D/'inputs.json')['checked']
    z=load(D/'repeat.json')
    assert z['first_receipt_sha']==digest(D/'w2-58-66.json')
    prev=load(D/'w2-58-66.json')['checked']['rows']
    assert [r[:18]for r in z['checked']['rows']]==prev
    assert list(map(sum,zip(*z['checked']['rows'])))[4:]==z['checked']['totals']
    for f in sorted(D.glob('w[012]-*.json')):
        v=load(f);k=v['checked']
        assert v['input_sha']==digest(D/'inputs.json')
        assert list(map(sum,zip(*k['rows'])))[4:]==k['totals']
        if f.stem=='w2-58-66':k=z['checked']
        assert [r[0]for r in k['rows']]==list(range(k['start'],k['stop']))
        g=k['id'];nr,ns=lock['cases'][g]
        for r in k['rows']:
            assert len(r)==19 and 0<=r[0]<ns and r[1]==nr and r[0]not in records[g]
            assert r[4]==2*nr*r[2] and r[7]==2*nr*r[3] and r[10]%r[2]==0 and 0<=r[10]<=r[4]
            assert r[13]>=r[14]>=r[15]>=r[17]>=r[18]>=0 and 0<=r[16]<=r[17]
            for p in [4,7,10]:assert r[p+2]<=r[p+1] and r[p+2]<=r[p]
            records[g][r[0]]=r
    for i,(nr,ns)in enumerate(lock['cases']):
        rs=records[i]
        missing=sorted(set(range(ns))-rs.keys())
        if full:assert not missing
        totals=list(map(sum,zip(*rs.values())))[13:]
        if full:assert totals[3]==0
        print('group',i,'missing',missing,'pairs, cap, matching, open, retry, union-only',totals)
if __name__=='__main__':check('--full'in sys.argv)
