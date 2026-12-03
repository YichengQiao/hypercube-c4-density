"""Physical projection for the three counts of 38. Uses no CUDA or search results."""
from pathlib import Path
import json,itertools,gzip,sys,struct,time
D=Path(__file__).resolve().parent
J=D.parents[1]
def price(k):return min(32+4*k,40+k-k%2,48)
def main():
    rows=json.loads((J/'phase63/nextfaces/high-five.json').read_text())
    spectra={tuple(sorted((m>>i*16&65535).bit_count()for i in range(5)))
       for n,m,_ in rows if n==56}
    assert spectra=={(8,12,12,12,12),(10,10,12,12,12)}
    def atlas(n):return json.load(gzip.open(J/f'phase64/census/atlas{n}.json.gz'))['graphs']
    a=atlas(132);b=atlas(131);assert len(a)==122 and len(b)==12114
    assert all(v.bit_count()<=25 for x in a+b for v in x[:6])
    upper={tuple(sorted(v.bit_count()for v in x[:6]))for x in a}
    choices={tuple(sorted(85-u-v for u,v in zip(x,z)))
       for x in upper for y in upper for z in set(itertools.permutations(y))}
    assert [q for q in choices if q.count(38)>=3]==[(38,38,38,44,44,44)]
    chambers=[q for q in itertools.combinations_with_replacement(range(14),4)
           if sum(q)==13 and sum(map(price,q))>=170]
    assert chambers==[(2,3,4,4),(3,3,3,4)] and all(sum(map(price,q))==170 for q in chambers)
    out=[]
    with gzip.open(J/'phase73/atlas/u20.gz')as f:
       for row in struct.iter_unpack('<8I',f.read()):
          s=[k.bit_count()for k in row[:6]]
          if sorted(s)!=[20,20,21,21,22,26]:continue
          h=s.index(26)
          pars=sorted([d for d in range(6) if d!=h],key=lambda d:(s[d],d))
          mask=0
          for index in range(32):
             x=sum((index>>b&1)<<d for b,d in enumerate(pars))
             old=(x%2**h)+((x>>(h+1))<<h)
             mask|=(1-(row[h]>>old&1))<<index
          counts=[]
          for p in range(4):
             sites=[y for y in range(8)if mask>>(4*y+p)&1]
             counts.append([len(sites),(sites[0]^sites[1]).bit_count()if len(sites)==2 else 0])
          assert sorted(counts)==[[1,0],[1,0],[2,2],[2,3]]
          out.append(mask)
    assert len(out)==35
    return dict(masks=out,sorted_distances=[2,3])
if __name__=='__main__':
    t=time.process_time();r=main();f=D/'triple.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=r,cpu=time.process_time()-t),indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==r
    txt=(D/'Triple79.lean').read_text(encoding="utf8")
    assert '['+','.join(map(str,r['masks']))+']'in txt
    print('All 35 projected charts checked.',time.process_time()-t)

