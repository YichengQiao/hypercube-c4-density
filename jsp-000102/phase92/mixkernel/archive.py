from prove import *
import gzip
def read(d):
    packets=[]
    for i,g in enumerate(groups()):
        c,_=model(g)
        b,a=project(c,(d/f'c{i}').read_text(),(d/f'p{i}').read_text())
        proof(i,b,a)
        def line(id,c,h=()):
            return ' '.join(map(str,[id,*c,0,*h]))
        packets.append('\n'.join([line(i,t)for i,t in b.items()]+[line(*q) for q in a]))
    assert len(packets)==64
    return packets
if __name__=='__main__':
    if not __debug__:raise ValueError
    f=P/'packets.json.gz'
    with tempfile.TemporaryDirectory()as d:
        unpack(Path(d));p=read(Path(d))
        if '--record'in sys.argv:
            assert not f.exists()
            f.write_bytes(gzip.compress(json.dumps(p).encode(),mtime=0))
        else:assert json.loads(gzip.decompress(f.read_bytes()))==p
        print('All 64 initial cores match the original indexed clauses and LRAT hints.')
