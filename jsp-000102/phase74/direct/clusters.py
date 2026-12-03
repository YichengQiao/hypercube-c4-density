"""Independently verify coverage by every near cluster. Also repeat sector 0 with the CPU prefilter."""
from run import *
H=D.parent/'high130'
def get(n):return json.loads((H/(n+'.json')).read_text())['checked']
def run(o):
 start=cpu()
 with tempfile.TemporaryDirectory()as td:
    p=Path(td)
    def build(src):
       exe=p/src.stem
       subprocess.run(['g++','-std=c++20','-march=native','-O3',src,'-o',exe],check=True)
       return exe
    refs=get('cluster')
    tmp=o.work or p
    if not o.work:
        import sys
        subprocess.run([sys.executable,'-B',H/'counts.py','--out',p/'inputs'],check=True)
        subprocess.run([build(H/'cluster.cpp'),p,'10'],input=(p/'inputs').read_bytes(),check=True)
    for k,(size,digest) in refs.items():assert (tmp/k).stat().st_size==size and seal(tmp/k)==digest
    data=(tmp/'inputs').read_bytes()
    src=[tmp/'25-10',tmp/'26-10']
    r=subprocess.check_output([build(D/'clusters.cpp'),*src],input=data)
    quotas=data.splitlines()[-9:]
    raw=get('counts')['placements'];rows=[]
    for k,b in enumerate(r.splitlines()):
        a,n=map(int,b.split());assert a==get(f'v{k}')['all']
        assert n==raw[quotas[k].decode().replace(' ','-')]
        rows.append([a,n])
    assert len(rows)==9
    with (p/'raw').open('wb')as f:
        subprocess.run([build(H/'scan.cpp'),*src,'0','1','226'],input=b'\n'.join(quotas),stdout=f,stderr=subprocess.PIPE,check=True,timeout=40)
    check=dict(rows=rows,cpu0=seal(p/'raw'))
    assert get('v0')['output']==[(p/'raw').stat().st_size,check['cpu0']]
    receipt=dict(checked=check,cpu_s=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(receipt)
    file=D/'clusters.json'
    if o.record:file.write_text(json.dumps(receipt,indent=2)+'\n')
    else:assert json.loads(file.read_text())['checked']==check
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--work',type=Path)
 run(p.parse_args())
