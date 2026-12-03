"""Canonicalize both physical sheets and masks under the same signed permutation."""
from roots import *
modes=('00','10','01','11')
def build():
    return code().split('set<Q>valid;')[0]+(D/'align.cpp').read_text()
def main(rec):
    t=cpu();inf=[Path(sys.argv[1]+m)for m in modes]
    for p,m in zip(inf,modes):
        assert stamp(p)==read(D/f'children{m}.json')['checked']['stamp']
    out=Path(sys.argv[2]);data=lines([sorted(banks()[1])])
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile(build(),exe)
        with out.open('wb')as f:r=subprocess.run([exe,*inf],input=data,stdout=f,stderr=subprocess.PIPE,check=True,timeout=75)
    ck=dict(stats=list(map(int,r.stderr.split())),file=stamp(out))
    info=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    path=D/'aligned.json'
    if rec:path.write_text(json.dumps(info,indent=1)+'\n')
    assert read(path)['checked']==ck
    print(info)
if __name__=='__main__':main('--record'in sys.argv)
