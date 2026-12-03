"""Rebuild the 3,365,856 -> 49,536 -> 8,154 input to the 302-facet extension audit."""
import argparse
from itertools import combinations
from math import comb
from collections import Counter
from gluing import *
from layout302 import chart,triples

def run(record):
    start=cpu()
    src=D.parents[1]/'phase63/transfer/caps.txt'
    regular=list(map(int,src.read_bytes().split()))
    tables=[];pos=0
    for d in range(1,5):
        width=1<<(1<<d)
        tables.append(regular[pos:pos+width]);pos+=width
    assert pos==len(regular)
    conditional=json.loads(gzip.decompress((P/'conditional-prices.json.gz').read_bytes()))
    keys={}
    for w,*vs in conditional:
        assert len(vs)==256 and w not in keys
        keys[w]=len(tables);tables.append(vs)
    assert len(keys)==83
    lines=[str(len(tables))]
    for table in tables:lines.append(' '.join(map(str,[len(table),*table])))
    def send(rows):
        lines.append(str(len(rows)))
        for goal,cells in rows:
            lines.append(f'{goal} {len(cells)}')
            for key,points in cells:
                lines.append(' '.join(map(str,(key,len(points),*points))))
    weights=(43,43,43,39,39,39)
    rows=[]
    for d in (4,3,2,1):
        for axes in combinations(range(6),d):
            active=sum(1<<a for a in axes)
            cells={}
            for x in range(64):
                coords=sum((x>>a&1)<<j for j,a in enumerate(axes))
                vals=cells.setdefault(x&~active,{})
                vals[coords]=x
            cells=[(d-1,tuple(v[j] for j in range(1<<d))) for v in cells.values()]
            rows.append((sum(weights[a] for a in axes),cells))
    assert len(rows)==56
    send(rows)
    gs=json.loads((P/'facet302.json').read_bytes())['classes']
    periods=[]
    for i,graph in enumerate(gs):
        occupied={x for x in range(64) if graph[6]>>x&1}
        translations=[a for a in range(1,64) if {x^a for x in occupied}==occupied]
        periods.append(translations)
        if not translations:continue
        assert translations==[56]
        lines.append(str(i));parts=[]
        for tri,cells in zip(triples,chart(tuple(graph[:7])),strict=True):
            parts.append((85+sum(weights[a] for a in tri),[(keys[w],holes) for w,pm,holes,slots in cells]))
        send(parts)
    official=json.loads((P/'period302.json').read_bytes())
    assert official['fixed_half_periods']==periods and sum(map(bool,periods))==14
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'audit'
        sp.run(['g++','-std=c++20','-O3',D/'period_front.cpp','-o',exe],check=True)
        raw=sp.check_output([exe],input=('\n'.join(lines)+'\n').encode())
    masks=[];boards=[]
    for line in raw.splitlines():
        i,h,g=line.split();i=int(i);h=int(h,16);g=int(g)
        assert h.bit_count()==14
        if i<0:masks.append(h)
        else:boards.append((i,h,g))
    masks.sort();boards.sort()
    expected=sorted(int(h,16) for h in gzip.decompress((P/'period302-open.txt.gz').read_bytes()).splitlines())
    assert expected==masks and len(set(masks))==len(masks)
    ref=[]
    for row in gzip.decompress((P/'filter302-open.txt.gz').read_bytes()).splitlines():
        i,h,g=row.split();ref.append((int(i),int(h,16),int(g)))
    assert len(set(boards))==len(boards) and boards==sorted(ref)
    assert all(g==0 for i,h,g in boards)
    checked=dict(translation_periods=periods,initial=comb(32,7),ordinary_partitions=len(rows),unconditioned=len(masks),
        conditional_board_tests=len(masks)*14,final=len(boards),by_fixed_graph=dict(sorted(Counter(i for i,h,g in boards).items())),
        sorted_masks_sha256=sha256(''.join(f'{m:016x}\n' for m in masks).encode()).hexdigest(),
        sorted_triples_sha256=sha256(''.join(f'{i} {h:016x} {g}\n' for i,h,g in boards).encode()).hexdigest(),
        stage63_caps_sha256=sha256(src.read_bytes()).hexdigest())
    met=dict(cpu_s=round(cpu()-start,4),peak_KiB=max(resource.getrusage(z).ru_maxrss for z in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    finish('period_front',checked,met,record);print(checked,met)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    run(p.parse_args().record)
