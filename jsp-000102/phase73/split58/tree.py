from color import *
import argparse,resource,time
def run(o):
    a=cpu();t=time.monotonic();p=o.work
    if not(p/'tree').exists():
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'tree.cpp','-o',p/'tree'],check=True)
        (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
    Q=[q for q in json.loads((D.parent/'near246/screen.json').read_bytes())['checked']['remaining']if q[0]==37]
    deck=json.loads(gzip.decompress((D/'cards.json.gz').read_bytes()))['checked']
    deck=[(i,*r[:6])for i,r in enumerate(deck)if sorted(u.bit_count()for u in r[:5])==[19,20,20,21,21]]
    assert len(deck)==6815
    sub=deck[::o.stride]
    data=(str(len(Q))+'\n'+''.join(' '.join(map(str,q))+'\n'for q in Q+sub)).encode()
    doc=subprocess.check_output([p/'tree',p/'bank',str(o.minimum),p/'stream5'],input=data,timeout=o.seconds)
    rows=[list(map(int,r.split()))for r in doc.splitlines()]
    assert [v[0]for v in rows]==[v[0]for v in sub]
    counts=[sum(v[k]for v in rows)for k in range(1,5)]
    ck=dict(rows=rows,counts=counts,input=digest(data),hash=digest((p/'stream5').read_bytes()))
    print(len(rows),counts,cpu()-a,time.monotonic()-t,flush=True)
    dst=D/f'tree{o.stride}-{o.minimum}.json.gz'
    if o.record:dst.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-a,wall_s=time.monotonic()-t)).encode(),mtime=0))
    else:assert ck==json.loads(gzip.decompress(dst.read_bytes()))['checked']
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--work',type=Path,required=True);a.add_argument('--stride',type=int,default=1);a.add_argument('--minimum',type=int,default=0);a.add_argument('--seconds',type=int,default=360);a.add_argument('--record',action='store_true')
    run(a.parse_args())
