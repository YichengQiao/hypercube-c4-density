"""Independent six-hole prism count and proof of atlas exhaustiveness."""
from run import *
def verify(o):
 start=cpu()
 with tempfile.TemporaryDirectory()as tmp:
    p=Path(tmp)
    for name in ['trit','marked']:
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/(name+'.cpp'),'-o',p/name],check=True)
    t=subprocess.run([p/'trit'],input=b'',capture_output=True,timeout=60,check=True)
    (p/'count').write_bytes(t.stdout)
    raw=gzip.decompress((D.parent/'near129/atlas.gz').read_bytes())
    v=subprocess.check_output([p/'marked',p/'count'],input=raw,timeout=60)
    checked=dict(counts=list(map(int,t.stderr.split())),atlas=list(map(int,v.split())),
                 atlas_sha=hashlib.sha256(raw).hexdigest(),mask_sha=seal(p/'count'),
                 positive=[[int(x)for x in l.split()]for l in t.stdout.splitlines()if int(l.split()[-1])])
 obj=dict(checked=checked,cpu_s=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 print(str(obj)[:380],obj['cpu_s'])
 path=D/'marked.json'
 if o.record:path.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(path.read_text())['checked']==checked
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--record',action='store_true')
 verify(a.parse_args())
