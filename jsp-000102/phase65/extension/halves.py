"""Necessary Fourier half-counts on all 63 nonzero characters, for each fixed root."""
from scout import *
from hashlib import sha256
import tempfile,subprocess as sp,time,resource,os
def cost():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def inp():
    tbls=[];src=iter(map(int,(D.parents[1]/'phase63/transfer/caps.txt').read_bytes().split()))
    for d in range(1,5):
        tbls.append(tuple(itertools.islice(src,1<<(1<<d))))
    assert next(src,None) is None
    keys={};
    for w,t in sorted(caps.items()):keys[w]=len(tbls);tbls.append(t)
    lines=[str(len(tbls))]+[' '.join(map(str,(len(t),*t))) for t in tbls]
    def push(id,rows):
        lines.append(f'{id} {len(rows)}')
        for target,cells in rows:
            lines.append(f'{target} {len(cells)}')
            for key,coords in cells:lines.append(' '.join(map(str,(key,len(coords),*coords))))
    weights=(43,43,43,39,39,39)
    parts=[]
    for d in range(1,5):
        for axes in itertools.combinations(range(6),d):
            active=sum(1<<a for a in axes)
            cells=[(d-1,tuple(x for x in range(64) if x&~active==base)) for base in range(64) if not base&active]
            parts.append((sum(weights[a] for a in axes),cells))
    push(-1,parts)
    for i,g in enumerate(roots):
        parts=[]
        for tri,cs in zip(L.triples,L.chart(g)):
            parts.append((85+sum(weights[a] for a in tri),[(keys[w],where) for w,p,where,mp in cs]))
        push(i,parts)
    return ('\n'.join(lines)+'\n').encode()
def run(record):
    start=cost()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'cap'
        sp.run(['g++','-std=c++20','-O3','-march=native',D/'halves.cpp','-o',exe],check=True)
        raw=sp.check_output([exe],input=inp())
    rows=[[int(v) for v in l.split()] for l in raw.splitlines()]
    assert len(rows)==21*63 and all(m for id,a,m in rows)
    controls=json.loads((F/'unrestricted302/real.json').read_bytes())['checked']['rows']
    # They satisfy all unconditioned and conditioned partition bounds at target 85.
    for i,a,m in rows:
        if i>=0:
            h=int(controls[i]['holes'],16)
            v=sum((h>>x&1)*((x&a).bit_count()%2) for x in range(64))
            assert m>>v&1
    s={}
    for i in range(-1,20):
        amap={a:[x for x in range(15) if m>>x&1] for j,a,m in rows if j==i}
        s[i]=amap
        print(i,collections.Counter((min(z),max(z)) for z in amap.values()),flush=True)
    data=json.loads(json.dumps(dict(rows=s,physical_controls=len(controls),ranks=63,table_sha256=sha256(raw).hexdigest())))
    c=dict(cpu_s=round(cost()-start,4),peak_KiB=max(resource.getrusage(i).ru_maxrss for i in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    fn=D/'halves.json'
    if record:fn.write_text(json.dumps(dict(checked=data,cost=c),separators=(',',':'))+'\n')
    else:assert data==json.loads(fn.read_bytes())['checked']
    print(c)
if __name__=='__main__':run('--record' in sys.argv)
