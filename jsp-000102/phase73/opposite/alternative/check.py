"""Fast ledger verification. Run run.py to re-execute the matching search."""
from run import *
def main():
    if not __debug__:raise RuntimeError('assertions needed')
    atlas=json.load(gzip.open(D.parents[2]/'phase64/census/atlas131.json.gz'))['graphs']
    s=''.join(' '.join(map(str,r[:7]))+'\n'for r in atlas)
    packed=hashlib.sha256(s.encode()).hexdigest()
    seals={k:hashlib.sha256(v.encode()).hexdigest()for k,v in get().items()}
    for k,n in enumerate((88,3575,16204)):
        obj=json.loads((D/f'{k}.json').read_text());ck=obj['checked']
        assert ck['source']==seals and ck['atlas']==packed
        raw=gzip.decompress((D/f'{k}.txt.gz').read_bytes())
        assert hashlib.sha256(raw).hexdigest()==ck['sha256']
        rows=[list(map(int,l.split()))for l in raw.splitlines()]
        assert len(rows)==n==ck['n']and all(v[0]==i and len(v)==4 and v[1]>=v[2]>=v[3]>=0 for i,v in enumerate(rows))
        assert list(map(sum,zip(*rows)))[1:]==ck['total']
        assert [v for v in rows if v[-1]]==ck['open']
        got=json.loads((D/'tails.json').read_text())['checked'].get(str(k),[])
        assert [v[:3] for v in ck['open']]==[[i,a,b] for i,r,shift,a,b,c in got]
        for i,r,shift,a,b,c in got:
            assert len(r)==19 and r[0].bit_count()==13 and 0<shift<64 and c==0
            assert r[13:]==[u.bit_count()+v.bit_count() for u,v in zip(r[1:7],r[7:13])]
            assert sum(r[13:])==248 and min(r[13:])==37
        print(k,n,ck['total'],'retired by translated scan',len(got))
if __name__=='__main__':main()

