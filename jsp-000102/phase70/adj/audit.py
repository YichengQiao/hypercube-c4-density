from far import *
def run():
    start=cpu();atlas=[]
    for n in (132,131):
        graph=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        atlas.extend(' '.join(map(str,[n,*r[:6]])) for r in graph)
    with tempfile.TemporaryDirectory()as td:
        f=Path(td)/'screen'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'independent.cpp','-o',f],check=True)
        proc=subprocess.run([f],check=True,text=True,input='\n'.join(atlas),capture_output=True)
    rows=sorted([int(i) for i in line.split()] for line in proc.stdout.splitlines())
    assert rows==sorted(json.loads(gzip.decompress((D/'far6.json.gz').read_bytes()))['checked']['rows'])
    assert proc.stderr.strip()=='46080 28'
    ck=dict(low=46080,high=28,rows=len(rows),physical_sha=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest())
    secs=round(cpu()-start,3);out=D/'audit.json'
    if '--record'in sys.argv:out.write_text(json.dumps(dict(checked=ck,cpu_s=secs),indent=1)+'\n')
    else:assert ck==json.loads(out.read_bytes())['checked']
    print(ck,secs)
if __name__=='__main__':run()
