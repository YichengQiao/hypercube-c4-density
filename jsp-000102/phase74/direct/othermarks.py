"""Apply the physical trit/mass argument independently to the other marked inputs."""
from run import *
import math
def run(o):
 start=cpu();k=o.k;mark=26 if k==130 and not o.high else 25
 assert not o.high or k==130
 m=32-mark;nom=math.comb(32,m)
 tri=(D/'trit.cpp').read_text().replace('103',str(k-mark)).replace('popcount(h)==6',f'popcount(h)=={m}').replace('uint64_t k=63;',f'uint64_t k={2**m-1};').replace('906192',str(nom))
 check=(D/'marked.cpp').read_text().replace('edges(g)==129',f'edges(g)=={k}').replace('popcount(h)==6',f'popcount(h)=={m}').replace('popcount(g[i])==26',f'popcount(g[i])=={mark}').replace('906192',str(nom))
 if k==130:
     gs=[]
     for j in range(18,22):
         gs.extend(r[:7] for r in struct.iter_unpack('<8I',gzip.decompress((J/f'phase73/atlas/u{j}.gz').read_bytes()))if any(x.bit_count()==mark for x in r[:6]))
 else:
     gs=[r[:7] for r in json.loads(gzip.decompress((J/f'phase64/census/atlas{k}.json.gz').read_bytes()))['graphs'] if any(x.bit_count()==mark for x in r[:6])]
 raw=b''.join(struct.pack('<8I',*r,0)for r in gs)
 with tempfile.TemporaryDirectory()as td:
    p=Path(td)
    for name,code in [('words',tri),('mass',check)]:
        subprocess.run(['g++','-I'+str(D),'-std=c++20','-O3','-march=native','-x','c++','-','-o',p/name],input=code.encode(),check=True)
    t=subprocess.run([p/'words'],input=b'',capture_output=True,timeout=25,check=True)
    (p/'count').write_bytes(t.stdout)
    v=subprocess.check_output([p/'mass',p/'count'],input=raw,timeout=18)
    checked=dict(counts=list(map(int,t.stderr.split())),atlas=list(map(int,v.split())),
                 atlas_sha=hashlib.sha256(raw).hexdigest(),mask_sha=seal(p/'count'),
                 positive=[[int(x)for x in l.split()]for l in t.stdout.splitlines()if int(l.split()[-1])])
 obj=dict(checked=checked,cpu_s=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 print(k,checked['atlas'],checked['counts'],obj['cpu_s'])
 path=D/('mark130h.json' if o.high else f'mark{k}.json')
 if o.record:path.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(path.read_text())['checked']==checked
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('k',type=int,choices=(130,131,132))
 a.add_argument('--high',action='store_true');a.add_argument('--record',action='store_true');run(a.parse_args())
