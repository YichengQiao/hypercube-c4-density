"""Canonicalize all minimum ordinary roots into a marked atlas."""
from scan import *
import collections
def digest(b):return hashlib.sha256(b).hexdigest()
def main(o):
    t=cpu();w=o.work
    h=collections.Counter();v=collections.Counter()
    f=D/'atlas.gz'
    if not o.verify:
        exe=w/'canon'
        subprocess.run(['g++','-march=native','-std=c++20','-O3',C/'canon.cpp','-o',exe],check=True)
        data=b''
        for k in (53,54):
            a=(w/f'{k}.txt').read_bytes()
            assert digest(a)==json.loads((D/f'{k}.json').read_text())['checked']['sha']
            data+=a
        s=subprocess.check_output([exe],input=data,timeout=60)
        packed=b''.join(struct.pack('<8I',*map(int,x.split()))for x in s.splitlines())
        if o.record:f.write_bytes(gzip.compress(packed,compresslevel=5,mtime=0))
        assert packed==gzip.decompress(f.read_bytes())
    raw=gzip.decompress(f.read_bytes())
    prev=();count=0
    for g in struct.iter_unpack('<8I',raw):
        assert g[:6]>prev;prev=g[:6]
        d=sorted(x.bit_count()for x in g[:6])
        assert d[-1]==26 and d[-2]<=22 and d[0]>=19 and sum(d)==129 and g[-2]%6==0
        key='-'.join(map(str,d[:-1]))
        h[key]+=1;v[key]+=g[-2]//6;count+=g[-1]
    r=dict(hist=h,labelled=v,rooted=count,packed_sha=digest(raw))
    dst=D/'atlas.json'
    print(sum(h.values()),sum(v.values()),count,sorted(h.items()),cpu()-t,flush=True)
    if o.record:dst.write_text(json.dumps(dict(checked=r,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert r==json.loads(dst.read_text())['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('work',type=Path,nargs='?');p.add_argument('--verify',action='store_true');p.add_argument('--record',action='store_true')
    main(p.parse_args())
