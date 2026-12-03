"""Repeat the shape-only search one rung lower. Compare inclusion-maximal covers."""
from independent import *
def run(o):
    t=cpu();t0=time.monotonic()
    a=gz(D/'prisms.json.gz')
    assert sha(gzip.decompress((D/'prisms.json.gz').read_bytes()))==json.loads((D/'independent.json').read_bytes())['checked']['input']
    lines=[]
    for tag in ['low','high']:
        lines.append(str(len(a[tag])))
        lines.extend(' '.join(map(str,r))for r in a[tag])
    if o.cover:assert sha(o.cover.read_bytes())==json.loads((D.parent/'near247/cover.json').read_bytes())['checked']['input']
    src=(D/'independent.cpp').read_text().replace('long tests=0','long exact36=0,tests=0')
    src=src[:src.index('   assert(n==27);fits++;')]+(D/'extra.hpp').read_text()+'\n'+src[src.index('}\nint main('):]
    src=src.replace('++n>27','++n>28').replace('<<actual.size()', '<<exact36<<" "<<actual.size()').replace('cout<<" 37','cout<<" 36')
    # Only the comparison is restricted to spectra compatible with a 263-edge opposite prism.
    import sys
    sys.path.insert(0,str(D.parent/'near247'))
    from spectra import catalogue
    good=sorted({z[1:]for z,r in catalogue()if z[0]==36})
    data=','.join('{'+','.join(map(str,r))+'}'for r in good)
    src=src.replace('if(argc>=2)assert(actual==legacy);',r"""
    set<array<int,5>> good{DATA};set<Masks> compatible;long top=0;
    for(auto row:actual){
        auto [a,r]=row;auto [b,z]=r;
        array<int,5> q;for(int i=0;i<5;i++)q[i]=popcount(a[i])+popcount(b[i]);
        sort(q.begin(),q.end());
        if(!good.count(q))continue;
        compatible.insert(row);if(popcount(z)==37)top++;
    }
    if(argc>=2)assert(compatible==legacy);
    cerr<<compatible.size()<<" "<<top<<" ";
    """.replace('DATA',data))
    with tempfile.TemporaryDirectory()as td:
        ex=Path(td)/'run'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',ex],input=src.encode(),check=True)
        p=subprocess.run([ex]+([o.cover]if o.cover else []),input='\n'.join(lines).encode(),capture_output=True,timeout=150)
        print(p.stderr.decode(),end='',flush=True)
        p.check_returncode()
    *counts,compared=map(int,p.stderr.split())
    assert compared==(234684 if o.cover else 0)
    ck=dict(counts=counts,sha256=sha(p.stdout),input=sha(gzip.decompress((D/'prisms.json.gz').read_bytes())))
    f=D/'min36.json'
    if o.out:o.out.write_bytes(p.stdout)
    r=dict(checked=ck,checked_cover_rows=compared,
           cpu_s=cpu()-t,wall_s=time.monotonic()-t0,
           peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:
        assert o.cover
        f.write_text(json.dumps(r,indent=2)+'\n')
    assert ck==json.loads(f.read_bytes())['checked']
    print(r)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for tag in ('cover','out'):a.add_argument('--'+tag,type=Path)
    a.add_argument('--record',action='store_true')
    run(a.parse_args())
