"""Group radius-six far facets by their unique nearest all-odd word."""
import sys,gzip,json,struct,hashlib,collections,functools,operator
from pathlib import Path
P=Path(__file__).resolve().parent
E=P.parents[1]/'phase90/even'
sys.path.insert(0,str(E))
import radius
def pack(a,b,c):
 return sum((((a>>(32*i))&0xffffffff)|(((b>>(32*i))&0xffffffff)<<32))<<(64*i)for i in range(6))|(c<<384)
def generate(k):
 v=gzip.decompress((E/f'pairs{k}.gz').read_bytes())
 s=gzip.decompress((E/f'sets{k}.gz').read_bytes())
 for f,raw in [(f'reverse{k}.json',v),(f'sets{k}.json',s)]:
    assert json.loads((E/f).read_text())['checked']['sha']==hashlib.sha256(raw).hexdigest()
 groups=collections.defaultdict(list)
 for line in s.splitlines():
    i,n,j,alpha,b,c,h,*joins=map(int,line.split())
    if b+c>8:continue
    a=int.from_bytes(v[48*i:48*i+24],'little')
    z=int.from_bytes(v[48*i+24:48*i+48],'little')
    w=radius.pivot(a,z,b,c)
    for m in joins:
       r=w if (m^w).bit_count()<32 else radius.MASK^w
       if (m^r).bit_count()+2*bool(b+c)!=6: continue
       base=pack(a^radius.two(a) if b else a,z^radius.two(z) if c else z,r)
       far=pack(a,z,m)
       assert (far^base).bit_count()==6 and far.bit_count()==301
       groups[base].append(far)
 assert len(groups)=={7:52,2:65}[k]
 assert len(set(x for v in groups.values()for x in v))==sum(map(len,groups.values()))=={7:384,2:215}[k]
 return groups
def core(v):return functools.reduce(operator.and_,v)
if __name__=='__main__':
 for i,(b,v)in enumerate(generate(int(sys.argv[1])).items()):
    print(i,len(v),301-core(v).bit_count(),len(set(x%2**384 for x in v)))
