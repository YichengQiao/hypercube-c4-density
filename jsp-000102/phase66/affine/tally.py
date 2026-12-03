"""Compare each intermediate physical mask, then reconcile the native and seven SAT endpoints."""
from front import *

def verify(save):
    start=cost();summ=[];openrows=[]
    cs={}
    for path in [D/'canonical5-6-7-8-10-11.json',D/'canonical0-1-2-3-4-9.json']:
        for c in json.loads(path.read_bytes())['checked']:cs[c['root']]=c
    assert set(cs)==set(range(12))
    sat={}; formula_totals=[]
    for name in ('sat4_3-6_2-8_2','sat0_5-9_5-s24'):
        for z in json.loads((D/(name+'.json')).read_bytes())['checked']:
            i,j,hs,nv,nc,sha,num,ph=z;ext='-s24' if i==9 else ''
            zz=(D/f'proof{i}-{j}{ext}.drat.gz').read_bytes()
            assert len(zz)==num and hashlib.sha256(zz).hexdigest()==ph
            sat[i,j]=int(hs,16);formula_totals.append([nv,nc,num])
    assert len(sat)==7
    for i in range(12):
        base=gzip.decompress((D/f'root{i}.gz').read_bytes());c=cs[i]
        assert hashlib.sha256(base).hexdigest()==c['index_sha256']
        full=[(int(h,16),int(n),int(g)) for h,n,g in (r.split() for r in base.splitlines())]
        assert len(full)==c['orbits'] and sum(n for h,n,g in full)==c['labels']
        assert all(full[j][0]<full[j+1][0] for j in range(len(full)-1))
        stages=json.loads((D/f'closed{i}.json').read_bytes())['checked']['steps'];prev=None
        for st in stages:
            z=gzip.decompress((D/f'tail{i}-{st["stage"]}.gz').read_bytes())
            assert hashlib.sha256(z).hexdigest()==st['tail_sha256'] and st['inputs']==(len(full) if prev is None else len(prev))
            here=set();labels=0
            for j,h,n,g in (r.split() for r in z.splitlines()):
                j=int(j);val=int(h,16),int(n),int(g)
                assert full[j]==val and j not in here and (prev is None or j in prev)
                here.add(j);labels+=val[1]
            assert len(here)==st['outputs'] and labels==st['output_labels'];prev=here
        for (r,j),h in sat.items():
            if r==i:assert full[j][0]==h
        tail=[j for j in sorted(prev) if (i,j) not in sat]
        for j in tail:
            h,n,g=full[j];openrows.append(f'{i} {j} {h:016x} {n} {g}\n')
        summ.append([i,c['labels'],len(full),len(prev),len(tail),sum(full[j][1] for j in tail)])
    z=''.join(openrows).encode();out=D/'remaining.txt.gz'
    if save:out.write_bytes(gzip.compress(z,mtime=0))
    else:assert gzip.decompress(out.read_bytes())==z
    result=dict(roots=summ,new_labels=sum(v[1] for v in summ),new_orbits=sum(v[2] for v in summ),unknown_orbits=len(openrows),
        unknown_labels=sum(v[-1] for v in summ),open_rows_sha256=hashlib.sha256(z).hexdigest(),proofs=7,
        proof_bytes=sum(x[2] for x in formula_totals))
    assert (result['new_labels'],result['unknown_orbits'],result['unknown_labels'])==(7403250,2008,3990)
    commit('summary',result,meter(start),save);print(result,meter(start),flush=True)
if __name__=='__main__':verify('--record' in sys.argv)
