"""Rebuild every ordered chart by unpacking marked-coordinate holes on Q6."""
import gzip,json,time,collections,itertools,sys,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent;M=D.parent/'middle'
def read(file):
    return json.loads(gzip.decompress(file.read_bytes()) if file.suffix=='.gz' else file.read_bytes())
def rebuild():
    c=list(map(int,(D.parents[1]/'phase63/transfer/caps.txt').read_text().splitlines()[3].split()))
    assert len(c)==65536
    layers={m:read(M/f'rows-{m}.json.gz')['checked']['rows'] for m in range(39,42)}
    dom=collections.defaultdict(set);single=set();sizes=collections.Counter()
    for group in read(M/'frontier.json.gz')['checked']['spectra']:
        m=group['near'][0]
        for refs in group['remaining_ids'].values():
            for ix in refs:
                g,w,*p=layers[m][ix]
                assert g==group['index'] and sorted(p)==group['near'] and sum(p)==247
                word=int(w,16)
                assert word.bit_count()==12
                sizes[m]+=1;sites=[v for v in range(64) if word>>v&1]
                positives={}
                for i in range(6):
                    a={v for v in sites if v>>i&1}
                    b=set(sites)-a
                    for side in (a,b):
                        if len(side) in (4,5):
                            positives[i]=side;single.add((len(side),p[i]))
                for i,j in itertools.combinations(positives,2):
                    cell=[0]*4
                    for v in sites:
                        t=(v in positives[i])+2*(v in positives[j])
                        # Remove the two selected bits starting with the larger one.
                        x=v
                        for a in (j,i):x=(x%(1<<a))+((x>>(a+1))<<a)
                        assert not (cell[t]>>x)&1
                        cell[t]|=1<<x
                    rest=tuple(x for q,x in enumerate(p) if q not in (i,j))
                    for H,a,b in [(cell,p[i],p[j]),([cell[t] for t in (0,2,1,3)],p[j],p[i])]:
                        key=tuple(x.bit_count() for x in H)+(a,b)
                        budget=[c[x] for x in H]
                        for z in (1,2):
                            for y in range(4):
                                if y&z:continue
                                budget.append(32-((65535^H[y])&(65535^H[y+z])).bit_count())
                        dom[key].add((tuple(budget),tuple(H),rest))
    assert sizes[41]==0 and sum(sizes.values())==3565
    return dom,single,sizes
def queries(board):
    _,holes,counts,arr=board
    bx=(1,2,4)
    cuts={b:dict(zip([x for x in range(8) if not x&b],v)) for b,v in zip(bx,arr)}
    for b in bx:
        j,l=[u for u in bx if u!=b]
        region=[b,b+j,b+l,b+j+l]
        a=(cuts[j][b],cuts[j][b+l])
        f=(cuts[l][b],cuts[l][b+j])
        target=tuple(counts[i] for i in region)+a+f
        if sum(target)==246:continue
        assert sum(target)==247
        yield bx.index(b),tuple(holes[i] for i in region)+(sum(a),sum(f)),target
def main():
    start=time.process_time()
    charts=read(D.parent/'near248/catalogue.json.gz')['checked']['charts']
    count248=0
    for chart in charts:
        h=int(chart['H'],16)
        assert h.bit_count()==12 and sum(chart['spectrum'])==248
        for bit in (1,2,4,8,16,32):
            assert sum(h>>x&1 for x in range(64) if bit&x)==6
        count248+=chart['representative_orbits']
    assert count248==74
    domains,single,sizes=rebuild()
    # The comparison module is never used to derive the independent domains.
    import geometry247
    assert domains==geometry247.generate()
    compact={(x[1]+x[3],x[2]+x[3],x[3],x[4],x[5]) for x in domains}
    a=read(D/'base-marked.json')['checked'];b=read(D/'geometry247.json')['checked']
    assert sorted(map(list,compact))==a['signatures'] and sorted(map(list,single))==a['singles']
    par=set(read(D/'parity.json')['checked']['ids'])
    scalar=[];physical=[];joint=[];low=[];types=collections.Counter()
    for idx,board in enumerate(read(D/'base.json.gz')):
        q=list(queries(board));assert q==list(geometry247.queries(board))
        if not all(key in domains for _,key,target in q):continue
        scalar.append(idx)
        if not all(any(min(x-y for x,y in zip(budget,target))>=0 for budget,H,cols in domains[key]) for _,key,target in q):continue
        physical.append(idx)
        if idx in par:
            joint.append(idx);types[tuple(board[0])]+=1
            if not q:low.append(idx)
    assert scalar==a['remaining_row_ids'] and physical==b['physical_pass']
    assert joint==b['parity_and_physical'] and len(joint)==109 and len(low)==3
    data=dict(balanced248=count248,front=[sizes[m] for m in (39,40,41)],classes=len(domains),charts=sum(map(len,domains.values())),
              signature_pass=len(scalar),physical_pass=len(physical),joint=len(joint),no247=low,
              types=sorted([[list(k),v] for k,v in types.items()]),
              joint_sha256=hashlib.sha256(json.dumps(joint,separators=(',',':')).encode()).hexdigest())
    secs=round(time.process_time()-start,3);fp=D/'audit-marked.json'
    if '--record' in sys.argv:fp.write_text(json.dumps(dict(checked=data,cpu_seconds=secs),indent=1)+'\n')
    else:assert read(fp)['checked']==data
    print(data,secs)
if __name__=='__main__':main()
