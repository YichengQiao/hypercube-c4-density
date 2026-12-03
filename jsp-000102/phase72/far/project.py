from odd import *
from hashlib import sha256
def digest(b):return sha256(b).hexdigest()
def run():
    start=cpu();results={}
    with tempfile.TemporaryDirectory()as tmp:
        p=Path(tmp);prepare(p)
        subprocess.run(['g++','-O3','-std=c++17',str(J/'phase71/five/orbits.cpp'),'-o',p/'ob'],check=True)
        def call(exe,b):
            return subprocess.run([p/exe],input=b,capture_output=True,check=True)
        for z in (39,41):
            stage=call('scan',(p/f'{z}.in').read_bytes())
            raw=stage.stdout.splitlines()
            payload=(p/'quota.in').read_bytes()+str(len(raw)).encode()+b'\n'+b'\n'.join(x.split(b' ',1)[1]for x in raw)
            second=call('quota',payload).stdout
            rows=[raw[int(i)] for i in second.splitlines()]
            final=call('ob',b'\n'.join(rows)).stdout
            ans=[list(map(int,r.split()))for r in final.splitlines()]
            assert sum(r[1]for r in ans)==len(rows)
            results[str(z)]=dict(spectra=[list(x)for x in spectra()if x[0]==z],
                stats=stage.stderr.decode().splitlines(),raw=len(raw),stage_hash=digest(stage.stdout),passed=len(rows),passed_hash=digest(second),rows=ans,
                cuts=sorted([list(c)+[v] for c,v in Counter((int(x.split()[0]),(int(x.split()[1])%2**32).bit_count())for x in rows).items()]))
            print(z,len(raw),len(rows),len(ans))
    file=D/'projection.json.gz'
    if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=results,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
    else:assert results==json.loads(gzip.decompress(file.read_bytes()))['checked']
    print('cpu',cpu()-start)
if __name__=='__main__':run()
