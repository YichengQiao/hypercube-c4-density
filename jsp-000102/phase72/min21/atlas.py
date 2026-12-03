"""Normalize the 130-edge output by the complete six-cube group."""
from layers import *
from collections import Counter
import struct
def digest(data):return hashlib.sha256(data).hexdigest()
def run(args):
    t=cpu()
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td)
        exe=wd/'canon'
        raw=args.raw
        if not raw:
            raw=wd/'physical.gz'
            subprocess.run([sys.executable,'-B',D/'layers.py','--out',raw],check=True)
        words=gzip.decompress(raw.read_bytes())
        lock=json.loads((D/'layers.json').read_bytes())['checked'];assert digest(words)==lock['sha']
        subprocess.run(['g++','-O3','-std=c++20','-march=native',J/'phase64/census/canon.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=words,timeout=args.time)
    blob=bytearray();hist=Counter();repetitions=labelled=0;last=None
    for l in out.splitlines():
        *g,m,f=map(int,l.split());assert len(g)==6 and (last is None or g>last)
        last=g;s=sorted(x.bit_count()for x in g)
        assert sum(s)==130 and s[0]==21 and 46080%m==0 and f>=1
        repetitions+=f;labelled+=m;hist['-'.join(map(str,s))]+=1
        blob+=struct.pack('<8I',*g,m,f)
    assert repetitions==lock['rows']
    ck=dict(hist=hist,orbits=sum(hist.values()),physical_records=repetitions,labelled=labelled,packed_sha=digest(blob))
    path=D/'atlas.gz'
    if args.record:
        path.write_bytes(gzip.compress(blob,compresslevel=3,mtime=0))
        result=dict(checked=ck,cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        (D/'atlas.json').write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert json.loads((D/'atlas.json').read_bytes())['checked']==ck and gzip.decompress(path.read_bytes())==blob
    print(ck,round(cpu()-t,3))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--raw',type=Path);p.add_argument('--time',type=int)
    run(p.parse_args())

