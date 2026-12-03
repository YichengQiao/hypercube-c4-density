from field83 import *
import volume
def words(t):
    # First merge the two presentations of the same lower side.
    f=t/'11_10_34_2.gz'
    other=t/'last.gz'
    later=t/'latest'
    later.mkdir(exist_ok=True)
    extra=later/f.name
    extra.write_bytes(other.read_bytes())
    a=volume.reduce(t,[f,extra])
    assert all(len(w)==15 for _,w in a)
    sp.run(['g++','-O3','-mpopcnt','-std=c++20',P/'parity.cpp','-o',t/'parity'],check=True)
    raw=''.join(' '.join(map(str,w))+'\n'for _,w in a).encode()
    ids=list(map(int,sp.check_output([t/'parity'],input=raw).split()))
    assert set(ids)<={0,1}
    chosen=[r for r,i in zip(a,ids,strict=True)if i]
    print('regular exceptions',len(a),len(chosen),flush=True)
    return [len(a),len(chosen),hash(raw),hash(bytes(ids))],chosen
if __name__=='__main__':
    t=Path('/tmp/el83')
    b,w=words(t)
    (t/'ten.gz').write_bytes(gzip.compress(json.dumps([b,w]).encode(),mtime=0))
    from sweep import go
    go(t,[None]*476453+w,476453,476453+len(w))
