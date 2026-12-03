from price import *
def go(t,seconds=92):
    s=cpu()
    W=json.loads(gzip.decompress((P/'words.gz').read_bytes()))['checked']['words']
    groups=[]
    for g in ['30','28','26']:
        for i in range(0,len(W[g]),40):
            if cpu()-s>seconds:raise RuntimeError('CPU cap')
            start=cpu()
            q=evaluate(t,int(g),i,40)
            record(P/f'd-{g}-{i}.gz',dict(checked=q,cpu=cpu()-start))
            groups.append(q)
    print(sum(q['labels']for q in groups),sum(len(z)-1 for q in groups for z in q['tail']),cpu()-s)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t);go(t,240)

