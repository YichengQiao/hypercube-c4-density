"""Enumerate every physical maximum independent set on the two classified prism sheets."""
from k4 import *
def extract():
    H,roots,atlas,filters=get()
    data=' '.join(map(str,(H,len(roots),len(atlas),len(filters))))+'\n'+''.join(' '.join(map(str,r))+'\n' for r in roots+atlas+filters)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'a';subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'prisms.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe,'sets'],input=data.encode())
    found=sorted(tuple(map(int,s.split()[1:])) for s in out.splitlines() if s.startswith(b'S '))
    assert len(set(found))==len(found)
    return roots,found
def main():
    start=cpu(); roots,found=extract()
    # Physical orientation: low 5 bits are ordinary; bit5 heavy; bit6 separates the 4/8 hole sheets.
    # Bucket by sheet pair to avoid repeated decoding in the all-row square test.
    groups=itertools.groupby(found,key=lambda v:v[:-1]);specnt=Counter();hist=Counter(); triples=[]
    for k,chunk in groups:
        i,*t=k;a,b=physical(roots[i]),physical(t)
        cs=len(a),len(b);assert cs==(128,132)
        forbidden=[(1<<x)|(1<<y) for x,y in a&b]
        L=list(chunk);hist[len(L)]+=1
        for *_,s in L:assert s.bit_count()==38 and not any(s&q==q for q in forbidden)
        counts=tuple(sorted(20+x.bit_count() for x in t[:5]));specnt[counts]+=len(L)
    ck=dict(labelled_graphs=len(found),distinct_pairs=sum(hist.values()),join_count_distribution=sorted(hist.items()),counts=[[list(s),n] for s,n in sorted(specnt.items())],sha256=hashlib.sha256(dump(found)).hexdigest())
    ck=json.loads(dump(ck));use=dict(cpu_seconds=round(cpu()-start,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record' in sys.argv:
        (D/'family.json').write_text(json.dumps(dict(checked=ck,usage=use),indent=1)+'\n')
        (D/'nears.json.gz').write_bytes(gzip.compress(dump(dict(roots=roots,rows=found)),mtime=0))
    else:assert json.loads((D/'family.json').read_bytes())['checked']==ck and json.loads(gzip.decompress((D/'nears.json.gz').read_bytes()))==dict(roots=roots,rows=list(map(list,found)))
    print(ck,use)
if __name__=='__main__':main()

