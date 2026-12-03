"""Recover all actual near graphs on every pair missed by the weak common board."""
from run import *
def name(r):return tuple(r[:6]+r[7:12]+r[13:])
def refine(aux,source,work):
    rec=json.loads((D/'left74.json').read_bytes())['checked']
    assert sha(source)==rec['source']
    groups={};c=collections.Counter()
    for data in rec['rows'].values():
        groups[tuple(data['q'])]=dict(data['left'])
    needed={}
    for i,line in enumerate(source.open()):
        v=list(map(int,line.split()));q=tuple(sorted(v[13:18]))+(37,)
        if c[q]in groups[q]:
            assert name(v) not in needed
            needed[name(v)]=[i,q,c[q],v[6],v[12],0]
        c[q]+=1
    with (work/'rest').open('w')as f:
        for line in aux.open():
            v=list(map(int,line.split()))
            if name(v) not in needed:continue
            d=needed[name(v)]
            assert (v[6]&d[3],v[12]&d[4])==(d[3],d[4])and v[6].bit_count()+v[12].bit_count()==37
            d[-1]+=1;f.write(line)
    assert len(needed)==sum(len(x)for x in groups.values())and all(x[-1]>0 for x in needed.values())
    return dict(aux=sha(aux),refined=list(needed.values()),n=sum(x[-1]for x in needed.values()),
                sha=sha(work/'rest'))
if __name__=='__main__':
    s=refine(*map(Path,sys.argv[1:4]))
    f=D/'rest.json'
    if '--record' in sys.argv:f.write_text(json.dumps(s,indent=1)+'\n')
    assert json.loads(json.dumps(s))==json.loads(f.read_bytes())
    print(s)
