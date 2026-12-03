"""Second physical prism enumeration independent of all hole, quota and LP screens."""
from pathlib import Path
import struct,hashlib,json,gzip,argparse,resource,time,subprocess,tempfile
D=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def gz(p):return json.loads(gzip.decompress(p.read_bytes()))
def extract(src):
    data={};low=[]
    for m in range(18,22):
        b=gzip.decompress((src/('u%d.gz'%m)).read_bytes())
        if m<=20:k=json.loads((D.parent/'sixwide'/('%d.json'%m)).read_bytes())['checked']['output_hash']
        else:k=json.loads((D.parent/'six21/merge.json').read_bytes())['checked']['packed_sha']
        assert sha(b)==k
        n=0
        for r in struct.iter_unpack('<8I',b):
            s=[v.bit_count()for v in r[:6]]
            assert sum(s)==130 and min(s)==m
            if 26 in s:low.append(list(r[:6]));n+=1
        data[str(m)]=[k,len(b)//32,n]
    bank=gz(D.parents[1]/'phase64/census/atlas132.json.gz')['graphs']
    high=[r[:6]for r in bank if any(v.bit_count()==25 for v in r[:6])]
    return dict(data=data,low=low,high=high)
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def main(o):
    t=cpu();t0=time.monotonic()
    fp=D/'prisms.json.gz'
    if o.sources:
        a=extract(o.sources)
        if o.record:fp.write_bytes(gzip.compress(json.dumps(a,separators=(',',':')).encode(),mtime=0))
        assert a==gz(fp)
    a=gz(fp)
    assert (len(a['low']),len(a['high']))==(421,4)
    lines=[]
    for tag in ['low','high']:
        lines.append(str(len(a[tag])))
        lines.extend(' '.join(map(str,r))for r in a[tag])
    if o.cover:assert sha(o.cover.read_bytes())==gz(D/'export.json.gz')['checked']['sha256']
    with tempfile.TemporaryDirectory()as td:
        ex=Path(td)/'run'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'independent.cpp','-o',ex],check=True)
        p=subprocess.run([ex]+([o.cover]if o.cover else []),input='\n'.join(lines).encode(),capture_output=True,timeout=180)
        print(p.stderr.decode(),end='',flush=True)
        p.check_returncode()
    *counts,compared=map(int,p.stderr.split())
    assert compared==(51276 if o.cover else 0) and counts[-1]==19867
    ck=dict(counts=counts,sha256=sha(p.stdout),input=sha(gzip.decompress(fp.read_bytes())))
    f=D/'independent.json'
    if o.out:o.out.write_bytes(p.stdout)
    r=dict(checked=ck,checked_cover_rows=compared,checked_sources=bool(o.sources),
           cpu_s=cpu()-t,wall_s=time.monotonic()-t0,
           peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:
        assert o.cover and o.sources
        f.write_text(json.dumps(r,indent=2)+'\n')
    assert ck==json.loads(f.read_bytes())['checked']
    print(r)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for tag in ('sources','cover','out'):a.add_argument('--'+tag,type=Path)
    a.add_argument('--record',action='store_true')
    main(a.parse_args())
