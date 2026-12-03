"""Cut at 38, orient the six-hole prism first; 103+105 ordinary edges."""
from prisms import *
import struct
target=[40]*3+[44]*2
def load_high():
    for n in range(18,22):
        for r in struct.iter_unpack('<8I',gzip.decompress((root/f'phase73/atlas/u{n}.gz').read_bytes())):
            if max(w.bit_count()for w in r[:6])==25:yield list(r[:6])
def setup(d):
    raw=gzip.decompress((root/'phase74/near129/atlas.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()==json.loads((root/'phase74/near129/atlas.json').read_bytes())['checked']['packed_sha']
    lo=list(struct.iter_unpack('<8I',raw));hi=list(load_high())
    assert len(lo)==65729 and len(hi)==40756
    low=set(tuple(sorted(w.bit_count()for w in r[:5]))for r in lo)
    p={tuple(sorted(u-y for u,y in zip(target,x)))for q in low for x in it.permutations(q)}
    def count(r):
        v=sorted(w.bit_count()for w in r)
        assert v.pop()==25 and v[-1]<25
        return tuple(v)
    high=[r for r in hi if count(r)in p]
    assert all(r[5].bit_count()==26 for r in lo)
    fn=d/'103bank';fn.write_bytes(b''.join(struct.pack('<7I',*r[:7])for r in lo))
    return fn,''.join(' '.join(map(str,r))+'\n'for r in [target,[len(low)],*sorted(low),[len(high)],*high]).encode()
def last(d):
    import last as generator
    low=generator.qs()
    high=json.load(gzip.open(root/'phase73/min37/prisms.json.gz'))['low']
    assert len(high)==421
    fn=d/'bank1'
    assert cores.seal(fn)==json.loads((here/'bank1.json').read_text())['checked']['sha']
    return fn,''.join(' '.join(map(str,r))+'\n'for r in [target,[len(low)],*sorted(low),[len(high)],*high]).encode()
def run(d,t=103):
    s=cores.cpu();w=time.monotonic()
    fn,src=setup(d) if t==103 else last(d);path=d/f'n{t}-0-1'
    with path.open('wb')as f:z=sp.run([d/'solve',fn,'1','25'if t==103 else'26'],input=src,stdout=f,stderr=sp.PIPE,check=True)
    counts=list(map(int,z.stderr.split()));assert path.stat().st_size==56*sum(counts[6:])
    obj=dict(checked=dict(counts=counts,sha=cores.seal(path)),cpu_s=cores.cpu()-s,wall_s=time.monotonic()-w,peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(obj)
    ref=here/(path.name+'.json')
    if '--record'in sys.argv:ref.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert obj['checked']==json.loads(ref.read_text())['checked']
if __name__=='__main__':run(Path(sys.argv[1]),104 if '--last' in sys.argv else 103)
