"""Independent mass count including all signed permutations of every upper prism."""
from generate import *
from collections import Counter
def main():
    start=cpu()
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'cross'
        compile((N/'cross.cpp').read_text(),exe)
        p=subprocess.run([exe],input=lines(banks75()),capture_output=True,check=True,timeout=130)
    rows=[list(map(int,v.split())) for v in p.stdout.splitlines()]
    costs=[list(map(int,v.split())) for v in p.stderr.splitlines()]
    targets=Counter()
    for split,axes,free,aut,even,qty in read(N/'physical.json')['checked']['stats']:
        assert not free and aut==1
        targets[split,*axes]+=qty*7680**2
    assert dict(targets)=={tuple(k):v for *k,v in rows}
    obj=dict(checked=dict(rows=rows,costs=costs),cpu_s=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    out=N/'cross.json'
    if '--record' in sys.argv:out.write_text(json.dumps(obj,indent=1)+'\n')
    assert read(out)['checked']==obj['checked']
    print(obj)
if __name__=='__main__':main()
