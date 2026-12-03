"""All read-mostly sparse retries with alternate integer translations on the CPU."""
from run import *
import tempfile,itertools
def translate(r,s):
    def perm(n,k):return sum(1<<(i^k)for i in range(n.bit_length())if n>>i&1)
    t=[s%(1<<d)+((s>>(d+1))<<d)for d in range(6)]
    return [perm(r[0],s)]+[perm(a,b)for a,b in zip(r[1:13],t+t)]+r[13:]
def main(o):
    t=cpu();w=time.monotonic()
    f=D/'tails.json'
    src=get()['other.cpp']
    kernel=get()['lower.cu'].split('template<int d>',1)[1].split('extern "C"',1)[0]
    src=src.replace('struct Filter{','template<int d>'+kernel.replace('__device__','').replace('__popc','popcount')+'struct Filter{')
    src=src.replace('if(32-popcount(a)<=q.cap)fn(i,j);','''if(32-popcount(a)>q.cap)continue;
         U g[6];for(int d=0;d<6;d++)g[d]=q.q[d]&b.b[j][d];
         int lo=32-q.cap;
         if(left<5,2,4,3,0,1>(g)<lo||left<4,2,1,5,0,3>(g)<lo||
            left<3,0,5,1,2,4>(g)<lo||left<2,1,5,4,3,0>(g)<lo)continue;
         fn(i,j);''')
    def line(r):return ' '.join(map(str,r))+'\n'
    results={}
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp,'check')
        subprocess.run(['g++','-march=native','-std=c++20','-O3','-x','c++','-','-o',exe],input=src,text=True,check=True)
        atlas=Path(tmp,'atlas');p=json.load(gzip.open(D.parents[2]/'phase64/census/atlas131.json.gz'))['graphs']
        atlas.write_text(''.join(line(g[:7])for g in p))
        for k in range(3):
            r=json.loads((D/f'{k}.json').read_text())['checked']
            assert sha(atlas)==r['atlas']
            todo={i:(a,b)for i,a,b,c in r['open']}
            if not todo:continue
            if o.data:
                h=o.data/str(k);assert sha(h)==r['input']
                j=[list(map(int,x.split()))for x in h.read_bytes().splitlines()]
                jobs={i:j[i+1]for i in todo}
            else:
                prev=json.loads(f.read_text())['checked'][str(k)]
                jobs={i:x for i,x,*_ in prev}
                assert set(jobs)==set(todo)
            head=[85-v for v in next(iter(jobs.values()))[-6:]]
            got=[]
            for shift in [63,31,57,12,17,42,43,58]:
                if not todo:break
                data=line(head)+''.join(line(translate(jobs[i],shift))for i in todo)
                p=subprocess.run([exe,atlas,'72','cpu'],input=data,text=True,capture_output=True,timeout=200,check=True)
                candidates=list(todo)
                for seq,(i,x) in enumerate(zip(candidates,p.stdout.splitlines(),strict=True)):
                    idx,a,b,c=map(int,x.split());assert idx==seq and (a,b)==todo[i]
                    if c==0:
                        del todo[i];got.append([i,jobs[i],shift,a,b,c])
            assert not todo
            results[str(k)]=sorted(got)
    data=dict(checked=results,cpu_s=round(cpu()-t,3),wall_s=round(time.monotonic()-w,3),
              peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:
        assert o.data;f.write_text(json.dumps(data,indent=2)+'\n')
    assert results==json.loads(f.read_text())['checked'];print(data)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--data',type=Path)
    main(p.parse_args())

