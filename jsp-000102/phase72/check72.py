"""Short native controls in the public source tree (not a new exhaustive placement scan)."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
def main():
    jobs=[('legacy','../phase66/native.py')]+[('review',*s.split())for s in [
        'far/replay.py --stock','p247/maxima.py','p247/atlas.py','p247/sheets.py',
        'highnew/replay.py','repeat/replay.py','p246/replay.py --quick --stock','p246/lean/coverage.py',
        'colors/rep.py','colors/large.py exact','colors/large.py dom','colorcheck/check.py',
        'colorcheck/orbits.py','colorcheck/burn.py','colorcheck/explicit.py',
        'bulk/compare.py','bulk/tails.py','exceptions/pack.py','decision.py']]
    out=Path(sys.argv[1])if len(sys.argv)>1 else None
    k=int(sys.argv[2])if len(sys.argv)>2 else 0
    rows=json.loads(out.read_bytes())[:k]if k else []
    assert len(rows)==k
    for job in jobs[k:]:
        rows.append(execute(job,D,None))
        if out:out.write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),sum(s['cpu_s'] for s in rows))
if __name__=='__main__':main()
