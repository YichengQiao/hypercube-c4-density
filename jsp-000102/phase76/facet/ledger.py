from prepare import *
def load(tag):
    a=json.loads((P/(tag+'.json')).read_text())
    return a,a['checked']
def inspect():
    records=[load(n) for n in ('four','others','heavy')]
    assert len({d['bank'] for _,d in records})==1
    assert records[1][1]['source']==records[2][1]['source']
    for k,inds in ((4,[0]),(5,[1,2])):
        rows=[r for i in inds for r in records[i][1]['rows']]
        assert sorted(r['id']for r in rows)==list(range(1 if k==4 else 20))
        assert all(not r['left'] and r['totals'][-1]==0 for r in rows)
        n=sum(r['n']for r in rows)
        assert n==(8787 if k==4 else 138366)
        print(k,n,list(map(sum,zip(*(r['totals']for r in rows)))))
    print('CPU, elapsed (s), peak child RSS (KiB)',sum(a['cpu']for a,_ in records),sum(a['wall']for a,_ in records),max(a['peak_kib']for a,_ in records))
    assert len(load('cpu')[1])==3
if __name__=='__main__':inspect()
