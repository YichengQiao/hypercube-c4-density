"""Independent saturated orbit check and complete promotion incidence by deletion."""
from generate import *
from direct import ADD
def main(rec):
    t=cpu();src=Path(sys.argv[1])
    ref=read(P.parent/'marked128/coresfull.json')['checked']
    assert stamp(src)[1]==ref['stream']
    eq=P.parent/'equality'
    s=source().split('int rank27')[0]+(eq/'add.cpp').read_text().split('vector<pair')[0]+ADD+(P/'mass.cpp').read_text()
    data=lines([[r[:5]for r in ref['rows']],inputs()[0]])
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile(s,exe)
        raw=subprocess.check_output([exe,src],input=data,timeout=95)
    sums,*rows=[list(map(int,v.split()))for v in raw.splitlines()]
    assert sums[0]==65729*103 and rows==ref['rows']
    ck=dict(deletions=sums,rows=rows,totals=list(map(sum,zip(*rows)))[5:])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=P/'mass.json'
    if rec:f.write_text(json.dumps(out,indent=1)+'\n')
    assert read(f)['checked']==ck
    print(out)
if __name__=='__main__':main('--record'in sys.argv)
