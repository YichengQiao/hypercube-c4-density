"""Conditional exclusions by increasing a non-minimum near quota."""
from joins import *
def run(pairs,out,record):
    t=cpu()
    src=buildjoins().split('int main(int argc')[0]+(D/'add.cpp').read_text()
    assert stamp(pairs)[1]==read(D/'pairs0-421.json')['checked']['stream_sha']
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'add';compile(src,exe)
        p=subprocess.run([exe,pairs,out],input=seeds(),capture_output=True,check=True,timeout=45)
    files={k:stamp(Path(str(out)+'-'+k))for k in ['all','core','exact','pairs']}
    assert files['all']==read(D/'joins0-421.json')['checked']['files']['exact']
    rows=[list(map(int,s.split()))for s in p.stdout.splitlines()]
    hist=[list(map(int,s.split()))for s in p.stderr.splitlines()]
    ck=dict(rows=rows,high=hist,totals=list(map(sum,zip(*rows)))[5:],files=files)
    lock=D/'add.json';r=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if record:lock.write_text(json.dumps(r,indent=1)+'\n')
    assert read(lock)['checked']==ck
    print(hist,ck['totals'],r['cpu_s'],r['peak_kib'])
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),'--record'in sys.argv)
