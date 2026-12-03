"""Mark the two other selected directions on every surviving 247-edge shore."""
import argparse, collections, gzip, hashlib, itertools, json, time
from pathlib import Path

D=Path(__file__).resolve().parent
SOURCE=D.parent/'middle'
def table(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def signatures():
    records=table(SOURCE/'frontier.json.gz')['checked']['spectra']
    mask=[sum(1<<x for x in range(64) if (x>>i)&1) for i in range(6)]
    pairs=set(); single=set(); n=0
    for minimum in (39,40,41):
        data=table(SOURCE/f'rows-{minimum}.json.gz')['checked']['rows']
        for group in records:
            if group['near'][0]!=minimum:continue
            for id in itertools.chain.from_iterable(group['remaining_ids'].values()):
                index,h,*q=data[id]
                assert index==group['index'] and sorted(q)==group['near']
                H=int(h,16);n+=1;points=[]
                for bit,degree in enumerate(q):
                    for side in (mask[bit],~mask[bit]):
                        v=(side&H).bit_count()
                        if v in (4,5):
                            points.append((v,degree,side));single.add((v,degree))
                for (x,a,s),(y,b,t) in itertools.permutations(points,2):
                    pairs.add((x,y,(s&t&H).bit_count(),a,b))
    assert n==3565 and len(pairs)==74
    assert all(degree>=40 for _,degree in single)
    return single,pairs

def marks(row):
    key,k,e,p=row;out=[]
    for i in range(3):
        j,l=[a for a in range(3) if a!=i]
        def on(d):
            starts=[x for x in range(8) if not x>>d&1]
            return sum(val for x,val in zip(starts,p[d],strict=True) if x>>i&1)
        a,b=on(j),on(l)
        size=sum(v for x,v in enumerate(e) if x>>i&1)+a+b
        assert size in (246,247)
        if size==247:out.append((k[2**i+2**j]+k[7],k[2**i+2**l]+k[7],k[7],a,b))
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--boards',default='base.json.gz')
    args=parser.parse_args()
    t=time.process_time();single,pairs=signatures()
    boardfile=D/args.boards
    raw=table(boardfile)
    rows=[i for i,x in enumerate(raw) if all(p in pairs for p in marks(x))]
    types=collections.Counter(tuple(raw[i][0]) for i in rows)
    states=collections.Counter(len(marks(raw[i])) for i in rows)
    sources=[SOURCE/'frontier.json.gz']+[SOURCE/f'rows-{i}.json.gz' for i in (39,40,41)]
    result=dict(input=digest(boardfile),sources={p.name:digest(p) for p in sources},source_count=len(raw),
                signatures=sorted(map(list,pairs)),singles=sorted(map(list,single)),remaining_row_ids=rows,
                distributions=sorted([list(k),n] for k,n in types.items()),by247=sorted(list(r) for r in states.items()))
    dst=D/(boardfile.name.removesuffix('.json.gz')+'-marked.json')
    if args.record:dst.write_text(json.dumps(dict(checked=result,cpu_s=round(time.process_time()-t,3)),indent=1)+'\n')
    else:assert json.loads(dst.read_bytes())['checked']==result
    print('retained',len(rows),'of',len(raw),result['distributions'],result['by247'])
if __name__=='__main__':main()
