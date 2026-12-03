"""Stream min-37 near slabs by exact matching and enumeration."""
from low import *
import argparse
def run(a):
    t=cpu();b=read(D/'low.json.gz')['checked'];lines=[]
    for group in [b['rows'],high(),b['maps']]:
        lines.append(str(len(group)))
        lines.extend(' '.join(map(str,r))for r in group)
    body=(R/'export.hpp').read_text().replace('36','37')
    body=body.replace('struct Visit','long hits=0;\nstruct Visit')
    body=body.replace('cout<<holes;', 'hits++; if(!PRINT)return;cout<<holes;')
    src=(R/'pair.cpp').read_text().replace('int main(){',body+'\nint main(){ios::sync_with_stdio(false);')
    src=src.replace('28)<=28)fit++;','27)<=27){each(a,b);fit++;}').replace('cout<<tests<<" "<<fit','cerr<<tests<<" "<<fit<<" "<<hits')
    with tempfile.TemporaryDirectory()as td:
        w=Path(td);out=Path(a.out)if a.out else w/'rows'
        cmd=['g++','-O3','-march=native','-std=c++20','-I'+str(R),'-DSTEP=1','-DPRINT='+str(int(not a.count)),'-x','c++','-','-o',w/'run']
        subprocess.run(cmd,input=src.encode(),check=True)
        with out.open('wb') as z:
            p=subprocess.run([w/'run'],input='\n'.join(lines).encode(),stdout=z,stderr=subprocess.PIPE,check=True)
        count=[list(map(int,r.split()))for r in p.stderr.splitlines()]
        assert len(count)==len(b['maps'])
        c=collections.Counter();prev=0
        for (_,_,u),r in zip(count,b['maps']):
            if u>prev:c[tuple(sorted(r[2:]))]+=u-prev
            prev=u
        print(sum(x[0]for x in count),sum(x[1]for x in count),prev,c,cpu()-t)
        if a.count:return
        with out.open('rb')as fd:H=hashlib.file_digest(fd,'sha256').hexdigest()
        ck=dict(count=count,sha256=H,bytes=out.stat().st_size)
        print(H,ck['bytes'])
        f=D/'export.json.gz'
        if a.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
        else:assert read(f)['checked']==ck
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--count',action='store_true')
    p.add_argument('--out');p.add_argument('--record',action='store_true')
    run(p.parse_args())
