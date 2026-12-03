"""An identity-based reader for the six affine carriers in the stage 65 front."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
E=D.parents[1]/'phase65/extension'
sys.path.insert(0,str(E))
import reduce as red
import slack,branch,board
from reduce import L,caps,roots,orbits,ts
from halves import cost,inp
import gzip,json,hashlib,tempfile,subprocess as sp,resource,time,os,collections,argparse
def meter(st):return dict(cpu_s=round(cost()-st,4),peak_KiB=max(resource.getrusage(j).ru_maxrss for j in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
def commit(name,v,metrics,save):
    path=D/(name+'.json');v=json.loads(json.dumps(v))
    if save:path.write_text(json.dumps(dict(checked=v,cost=metrics),separators=(',',':'))+'\n')
    else:assert json.loads(path.read_bytes())['checked']==v
def front(ids,save,use_cache=False):
    st=cost()
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);exe=wd/'front';out=wd/'out'
        if not use_cache:
            sp.run(['g++','-O3','-std=c++20','-march=native',E/'hyperplane.cpp','-o',exe],check=True)
            inp0=inp()
        pubs=json.loads((E/'hyperplane.json').read_bytes())['checked']['root_coset_rows']
        wanted={i:sum(z[3] for z in pubs if z[0]==i) for i in ids}
        raw={i:[] for i in ids}
        if use_cache:
            with open('/tmp/q8-affine65-output','rb') as fp:
                for l in fp:
                    i=int(l.split(b' ',1)[0])
                    if i in raw:raw[i].append(l)
        else:
            for i in ids:
                got=sp.check_output([exe,str(i),out,str(i)],input=inp0).splitlines()
                assert len(got)==7 and int(got[0].split()[-1])==11283552
                raw[i]=out.read_bytes().splitlines(keepends=True)
        checked={}
        for i in ids:
            assert len(raw[i])==wanted[i]
            rows=orbits(i,[r.split() for r in raw[i]])
            blob=''.join(f'{h:016x} {n} {g}\n' for h,n,g in rows).encode()
            dest=D/f'root{i}.gz'
            if save:dest.write_bytes(gzip.compress(blob,mtime=0))
            else:assert gzip.decompress(dest.read_bytes())==blob
            checked[i]=dict(labels=wanted[i],orbits=len(rows),distribution=dict(collections.Counter(g for _,n,g in rows)),source_sha256=hashlib.sha256(b''.join(raw[i])).hexdigest(),index_sha256=hashlib.sha256(blob).hexdigest())
            print(i,checked[i],flush=True)
    commit('front'+'-'.join(map(str,ids)),checked,meter(st),save)
def cases(i):return [(int(h,16),int(n),int(g)) for h,n,g in (r.split() for r in gzip.decompress((D/f'root{i}.gz').read_bytes()).splitlines())]
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('roots',type=int,nargs='+');p.add_argument('--record',action='store_true');p.add_argument('--cached',action='store_true');a=p.parse_args();front(a.roots,a.record,a.cached)
