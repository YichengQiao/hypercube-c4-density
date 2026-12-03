"""Check all quoted local capacities and all physical/directional words actually used at equality."""
from gluing import *
def run(save):
    t=cpu()
    tables={r[0]:r[1:] for r in json.loads(gzip.decompress((P/'conditional-prices.json.gz').read_bytes()))}
    spots={}
    for line in gzip.decompress((P/'slot302.txt.gz').read_bytes()).splitlines():
        w,h,*spec=map(int,line.split());assert (w,h) not in spots;spots[w,h]=spec
    direction={}
    for line in gzip.decompress((P/'optimal302-tables.txt.gz').read_bytes()).splitlines():
        w,h,*spec=map(int,line.split());direction[w,h]=spec
    inp=[f'{w} {h} {val} {int((w,h) in spots)}' for w,row in tables.items() for h,val in enumerate(row)]
    assert set(direction)==set(spots) and len(spots)==942 and len(inp)==83*256
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'conditional'
        sp.run(['g++','-O3','-std=c++20','-march=native',D/'conditional.cpp','-o',exe],check=True,capture_output=True)
        result=sp.check_output([exe],input=(str(len(inp))+'\n'+'\n'.join(inp)+'\n').encode()).splitlines()
    seen=set()
    for line in result:
        w,h,*words=map(int,line.split());assert words==spots[w,h] and (w,h) not in seen;seen.add((w,h))
        v={sum(((p>>(8*j))&255).bit_count()<<(5*j) for j in range(3))+((p>>24).bit_count()<<15) for p in words}
        assert sorted(v)==direction[w,h]
    assert seen==set(spots)
    checked=dict(bottom_Q4_classes=len(tables),conditional_capacities=len(inp),saturated_pairs=len(spots),
                 physical_words=sum(map(len,spots.values())),max_words=max(map(len,spots.values())),
                 sorted_atoms_sha256=sha256(b'\n'.join(sorted(result))+b'\n').hexdigest())
    cost=dict(cpu_s=round(cpu()-t,3),peak_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    finish('conditional',checked,cost,save);print(checked,cost)
if __name__=='__main__':run('--record' in sys.argv)
