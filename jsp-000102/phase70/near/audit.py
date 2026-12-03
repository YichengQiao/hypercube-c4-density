"""Direct labelled transport audit, starting BEFORE frontier's 5,159 exclusions."""
from pathlib import Path
import argparse,gzip,hashlib,itertools,json,collections,time
D=Path(__file__).resolve().parent;J=D.parents[1];M=J/'phase69/middle'
def read(f):return json.loads(gzip.decompress(f.read_bytes()))['checked']
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def data():
    proofs=[];sources={}
    def get(f):
        sources[f.relative_to(J).as_posix()]=sha(f)
        return read(f)
    def add(f,i,h,q,s):
        assert type(s)==bool
        proofs.append([f.relative_to(J).as_posix(),i,h,q,s])
    for f in sorted(M.glob('term-*.json.gz')):
        tin=get(f)
        for i,r in enumerate(tin['cases']):
            if r['answer']is False:add(f,i,r['holes'],tin['degrees'],False)
    f=M/'residual.json.gz'
    for i,r in enumerate(get(f)):
        assert r['status']is False
        degrees=read(M/('term-'+r['case']+'-q-first.json.gz'))['degrees']
        add(f,i,r['holes'],degrees,False)
    for f in [D/'proofs.json.gz', D.parent/'balanced.json.gz']:
        for i,r in enumerate(get(f)['charts']):add(f,i,r['holes'],r['q'],r['sat'])
    nodes=[]
    for m in [39,40,41]:
        rows=get(M/f'rows-{m}.json.gz')['rows']
        for k in get(M/f'quota-{m}.json.gz')['ids']:
            _,h,*q=rows[k];nodes.append([m,k,h,q])
    assert len(nodes)==8724 and len({(m,k)for m,k,h,q in nodes})==8724
    return sources,proofs,nodes

def points(w):return [x for x in range(64) if w>>x&1]
def move(a,p):return sum(((a>>p[i])&1)<<i for i in range(6))

def create(proofs,nodes):
    goal=collections.defaultdict(lambda:collections.defaultdict(list))
    for row,(m,k,h,q)in enumerate(nodes):
        b=sorted(range(6),key=lambda i:q[i])
        w=sum(1<<move(x,b) for x in points(int(h,16)))
        goal[tuple(sorted(q))][w].append((row,b))
    ans=[None]*len(nodes)
    for ix,(f,i,h,q,sat)in enumerate(proofs):
        targets=goal[tuple(q)]
        pts=points(int(h,16))
        for p in itertools.permutations(range(6)):
            if not all(q[t]==q[p[t]] for t in range(6)):continue
            vs=[move(z,p)for z in pts]
            for a in range(64):
                w=sum(1<<(a^x)for x in vs)
                for row,b in targets.pop(w,[]):
                    # Return map from the source proof to the raw row.
                    axes=[b[p.index(t)]for t in range(6)]
                    tr=sum(2**b[t]for t in range(6)if a & (2**t))
                    ans[row]=[ix,''.join(map(str,axes)),tr]
    assert None not in ans
    return ans

def verify(proofs,nodes,transports):
    use=collections.Counter()
    for (m,k,h,q),(ref,image,d) in zip(nodes,transports,strict=True):
        assert 0<=ref<len(proofs) and sorted(image)==list('012345') and 0<=d<64
        f,i,mask,quota,status=proofs[ref]
        assert all(q[int(axis)]==quota[j] for j,axis in enumerate(image))
        expected=set(points(int(h,16)))
        for x in points(int(mask,16)):
            y=d
            for j,axis in enumerate(image):
                if x>>j&1:y^=1<<int(axis)
            expected.remove(y)
        assert not expected
        balanced=all(sum((x>>i)&1 for x in points(int(h,16)))==6 for i in range(6))
        assert balanced or not status
        use[(f[:7],balanced,status)]+=1
    return sorted([*k,v]for k,v in use.items())

def endpoints():
    cap=list(map(int,(J/'phase63/transfer/caps.txt').read_text().splitlines()[3].split()))
    assert len(cap)==65536 and max(c-2*x.bit_count()for x,c in enumerate(cap))==36
    allq={q for q in itertools.combinations_with_replacement(range(39,45),6) if sum(q)==247 and sum(q[2:])<=168}
    available=set()
    for m in [39,40,41]:available.update(map(tuple,read(M/f'rows-{m}.json.gz')['near_sextuples']))
    assert len(allq)==21 and available==allq
    ed=[tuple(map(int,row.split()))for row in (J/'phase69/matching/near298.edges').read_text().splitlines()]
    assert len(ed)==len(set(ed))==298 and all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in ed)
    nbr=[set()for _ in range(128)]
    for x,y in ed:nbr[x].add(y);nbr[y].add(x)
    assert all(len(nbr[x]&nbr[y])<=1 for x in range(128)for y in range(x))
    holes={x for x in range(64) if x+64 not in nbr[x]}
    assert len(holes)==12
    counts=[sum((x>>i)&1 for x in holes)for i in range(6)]
    assert [min(c,12-c)for c in counts]==[6,5,6,6,6,4]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    t=time.process_time();dst=D/'transports.json.gz'
    endpoints()
    sources,proofs,nodes=data()
    if args.record:tfs=create(proofs,nodes)
    else:tfs=read(dst)['transports']
    result=dict(sources=sources,proofs=proofs,nodes=[[m,k]for m,k,_,_ in nodes],transports=tfs,tally=verify(proofs,nodes,tfs))
    sec=round(time.process_time()-t,3)
    if args.record:
        dst.write_bytes(gzip.compress(json.dumps(dict(checked=result,cpu_s=sec),separators=(',',':')).encode(),mtime=0))
    else:assert read(dst)==result
    print(len(nodes),len(set(r[0]for r in tfs)),result['tally'],sec)
if __name__=='__main__':main()

