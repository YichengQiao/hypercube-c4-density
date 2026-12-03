"""Produce the complete three-spectrum min-21 atlas from 53+56 and 54+55 boards."""
from atlas import *
def run(o):
    t=cpu()
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td);exe=wd/'canon';raw=o.raw
        if not raw:
            raw=wd/'physical54.gz'
            subprocess.run([sys.executable,'-B',D/'layers54.py','--out',raw],check=True)
        inp=gzip.decompress(raw.read_bytes())
        spec=json.loads((D/'layers54.json').read_bytes())['checked'];assert digest(inp)==spec['sha']
        subprocess.run(['g++','-O3','-std=c++20','-march=native',J/'phase64/census/canon.cpp','-o',exe],check=True)
        text=subprocess.check_output([exe],input=inp,timeout=o.time)
    del inp
    print("54 normalized",text.count(b'\n'),round(cpu()-t,3),flush=True)
    fixed=gzip.decompress((D/'atlas.gz').read_bytes())
    assert digest(fixed)==json.loads((D/'atlas.json').read_bytes())['checked']['packed_sha']
    it=iter(struct.iter_unpack('<8I',fixed));next53=next(it,None)
    blob=bytearray();hist=Counter();labelled=used=0
    def put(q):
        nonlocal labelled
        s=tuple(sorted(v.bit_count()for v in q[:6]))
        assert s in ((21,21,21,21,23,23),(21,21,21,21,21,25),(21,21,22,22,22,22))
        assert 46080%q[-2]==0
        hist['-'.join(map(str,s))]+=1;labelled+=q[-2]
        blob.extend(struct.pack('<8I',*q))
    last=None;overlap=0
    for l in text.splitlines():
        q=tuple(map(int,l.split()));r=q[:6]
        assert not last or r>last
        last=r;used+=q[-1]
        while next53 and next53[:6]<r:
            put(next53);next53=next(it,None)
        if next53 and next53[:6]==r:
            overlap+=1;assert next53[6]==q[6]
            q=(*q[:-1],q[-1]+next53[-1]);next53=next(it,None)
        put(q)
    while next53:put(next53);next53=next(it,None)
    assert used==spec['rows']and len(fixed)//32-overlap==9755
    ck=dict(atlas54_rows=text.count(b'\n'),canonical54_sha=digest(text),overlap=overlap,
            hist=hist,count=len(blob)//32,labelled=labelled,packed_sha=digest(blob))
    if o.output:o.output.write_bytes(gzip.compress(blob,compresslevel=3,mtime=0))
    data=dict(checked=ck,cpu_s=round(cpu()-t,3),peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              peak_self_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if o.record:(D/'build.json').write_text(json.dumps(data,indent=2)+'\n')
    else:assert json.loads((D/'build.json').read_bytes())['checked']==ck
    print(data)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--raw',type=Path);p.add_argument('--time',type=int)
    p.add_argument('--output',type=Path);run(p.parse_args())

