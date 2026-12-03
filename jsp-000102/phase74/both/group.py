"""Group aligned records while bounding lost information on both sheets."""
from align import *
def main(rec):
    t=cpu();d=int(sys.argv[1]);inp=Path(sys.argv[2]);dest=Path(sys.argv[3])
    assert stamp(inp)==read(D/'aligned.json')['checked']['file']
    data=lines([sorted(banks()[1])])
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile(build().split('int main(')[0]+(D/'group.cpp').read_text(),exe)
        report=subprocess.check_output([exe,str(d),inp,dest],input=data,timeout=70)
    rows=[list(map(int,v.split()))for v in report.splitlines()]
    ck=dict(rows=rows,totals=list(map(sum,zip(*rows))),cores=stamp(dest),link=stamp(Path(str(dest)+'-map')))
    info=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    path=D/f'group{d}.json'
    if rec:path.write_text(json.dumps(info,indent=1)+'\n')
    if path.exists():assert read(path)['checked']==ck
    print(info)
if __name__=='__main__':main('--record'in sys.argv)
