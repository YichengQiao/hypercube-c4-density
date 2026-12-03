from atlas import *
def run(o):
    t=cpu();table=gzip.decompress((D/'atlas.gz').read_bytes())
    ref=json.loads((D/'atlas.json').read_text())['checked'];assert digest(table)==ref['packed_sha']
    words=list(struct.iter_unpack('<8I',table));n=len(words);assert n==ref['orbits']
    s=''.join(' '.join(map(str,r))+'\n'for r in words).encode()
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td);exe=wd/'go'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'mass.cpp','-o',exe],check=True)
        r=subprocess.check_output([exe],input=s)
    info=[list(map(int,l.split()))for l in r.splitlines()];assert len(info)==n
    extra=b''.join(table[32*i:32*i+32]for i,k,h in info if not h)
    if o.extra:o.extra.write_bytes(gzip.compress(extra,mtime=0))
    hist=Counter()
    for i,k,h in info:hist[f'{k},{h}']+=1
    ck=dict(all=n,rows_sha=digest(r),only53=len(extra)//32,only53_sha=digest(extra),axes=hist)
    res=dict(checked=ck,cpu_s=round(cpu()-t,3))
    print(res)
    if o.record:(D/'mass.json').write_text(json.dumps(res,indent=2)+'\n')
    else:assert json.loads((D/'mass.json').read_bytes())['checked']==ck
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--extra',type=Path)
    run(p.parse_args())
