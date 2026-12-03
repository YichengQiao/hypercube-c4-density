"""Legacy controls, front-end censuses and ledger audits. See README for full scans."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[('legacy','../phase66/native.py')]+[('review',*s.split()) for s in [
   'atlas/check.py','near246/replay.py','near247/replay.py',
   'z37/replay.py','split58/replay.py','min37/cold.py --full --sources ../atlas',
   'near248/mixed.py','near248/audit.py','near248/atlas.py','opposite/alternative/check.py',
   'opposite/alternative/tails.py','opposite/check/sanity.py',
   'stars/prices.py','stars/starcnf.py','decision.py','opposite/record.py','final/decision.py','opposite/check/summary.py --full','odd58/replay.py']]
if __name__=='__main__':
    out=Path(sys.argv[1])if len(sys.argv)>1 else None
    k=int(sys.argv[2])if len(sys.argv)>2 else 0
    rows=json.loads(out.read_bytes())[:k]if k else []
    assert len(rows)==k
    for job in JOBS[k:]:
        rows.append(execute(job,D,None))
        if out:out.write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),sum(s['cpu_s']for s in rows))
