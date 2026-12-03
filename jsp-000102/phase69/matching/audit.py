"""Physical read-back. No SAT engine, packed matching engine or catalogue generator."""
import argparse, collections,gzip,hashlib,itertools,json,time
from pathlib import Path
D=Path(__file__).resolve().parent
def edges6(g):
    E=set()
    for d,m in enumerate(g):
        slot=0
        for x in range(64):
            if x>>d&1:continue
            if m>>slot&1:E.add((x,x^(1<<d)))
            slot+=1
        assert slot==32
    return E
def relabel(x):return (x&31)|((x&32)<<1)|((x&64)>>1)
def phys(row,roots):
    i,*hi,sites=row
    return {tuple(sorted(map(relabel,e))) for e in edges6(roots[i])|{(x+64,y+64) for x,y in edges6(hi)}|{(x,x+64) for x in range(64) if sites>>x&1}}
def main():
    t=time.process_time();found=json.loads(gzip.decompress((D/'nears.json.gz').read_bytes()));rows,roots=found['rows'],found['roots']
    # Real physical face supports, enumerated independently in address (=low six) then heavy (=bit 6) coordinates.
    faces=[]
    for a,b in itertools.combinations([1<<j for j in range(7)],2):
        for x in range(128):
            if not x&(a|b):faces.append([(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)])
    assert len(faces)==672
    counts=collections.Counter(); graphs=set();geometry=collections.Counter();ident=[]
    for row in rows:
        g=phys(row,roots);e=[0]*7
        for x,y in g:assert 0<=x<y<128 and (x^y).bit_count()==1;e[(y^x).bit_length()-1]+=1
        assert len(g)==298 and e[-1]==52 and e[5]==38 and sum(e[:6])==246
        words=sorted(g);h=hashlib.sha256(bytes(c for p in words for c in p)).hexdigest();graphs.add(h)
        hists=[0]*5
        for f in faces:hists[sum(x in g for x in f)]+=1
        assert hists[-1]==0
        n=[sum((x,x+64) not in g for x in range(b,b+32)) for b in (0,32)]
        assert n==[4,8];counts[tuple(sorted(e[:6]))]+=1;geometry[tuple(hists)]+=1
        if not ident:
            r=next(i for i,z in enumerate(faces) if all(v not in g for v in z) or sum(v in g for v in z)==3)
            tgraph=g|set(faces[r]);assert all(v in tgraph for v in faces[r]);ident=[h,r,hists,faces[r]]
            out=D/'near298.edges';txt=''.join(f'{x} {y}\n' for x,y in words).encode()
            if '--record' in __import__('sys').argv:out.write_bytes(txt)
            else:assert out.read_bytes()==txt
    assert len(graphs)==len(rows)==3648
    result=dict(distinct=len(graphs),spectra=[[list(k),v] for k,v in sorted(counts.items())],physical_digest=hashlib.sha256(''.join(sorted(graphs)).encode()).hexdigest(),histograms=[[list(k),v] for k,v in sorted(geometry.items())],near_control=ident)
    result=json.loads(json.dumps(result));c=round(time.process_time()-t,3)
    if '--record' in __import__('sys').argv:(D/'audit.json').write_text(json.dumps(dict(checked=result,cpu_seconds=c),indent=1)+'\n')
    else:assert json.loads((D/'audit.json').read_bytes())['checked']==result
    print('all 3648 seven-cubes, 2451456 individual squares, min-axis 38 and heavy 52;',c,'CPU s')
if __name__=='__main__':main()

