"""Reproduce the initial 80,000 price decisions or sample scalar tables."""
import argparse,tempfile
from batch import *
def ledger():
    checked=0;tail=[];nodes=0; direct=0
    result=dict(sha256_plain=[])
    for j in range(8):
        src=gzip.decompress((P/f'first{j:02d}.json.gz').read_bytes())
        result['sha256_plain'].append(hashlib.sha256(src).hexdigest())
        z=json.loads(src)['checked']
        assert z['start']==checked and z['end']==checked+10000
        assert z['cfg']==c and len(z['data'])==10000
        cur=[]
        for i,a in enumerate(z['data'],checked):
            if a is not None:
                assert len(a)==8
                nodes+=a[4]
            if good(a,c):
                direct+=a[0]<1
            else:cur.append(i)
        assert cur==z['tail'];tail.extend(cur)
        checked+=10000
    result.update(checked=checked,closed=checked-len(tail),direct=direct,open_priced=len(tail),unpriced=246924-checked,nodes=nodes)
    return result
def main():
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path,nargs='?')
    parser.add_argument('--ledger',action='store_true')
    parser.add_argument('--sample',action='store_true')
    parser.add_argument('--scalar',action='store_true')
    ns=parser.parse_args()
    result=ledger()
    assert result==json.loads((P/'summary.json').read_bytes())
    print({k:v for k,v in result.items()if k!='sha256_plain'},flush=True)
    if ns.ledger:return
    if not ns.directory:parser.error('Pass the directory containing 5.gz')
    sys.path.insert(0,str(J/'phase85/fast17'))
    import fast,byte,planner,nine
    st=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        t=Path(tmp)
        if ns.sample or ns.scalar:
            fast.gap.make(t);nine.compile_scalar(t);exe=t/'scalar'
        else:
            fast.build(t);byte.build_byte(t);planner.make_plan(t);exe=t/'quick'
        run(ns.directory,exe,0,8,control=ns.sample)
    print('CPU seconds including compilation',round(cpu()-st,3))
if __name__=='__main__':main()
