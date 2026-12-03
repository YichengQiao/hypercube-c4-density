"""Independent controls and receipt checks. Run on Linux."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[
  "../phase66/native.py",
  "../phase75/witness75.py",
  "roles/ztest.py",
  "roles/sum.py",
  "roles/sum.py --overlap",
  "roles/joint87.py",
  "two/two.py",
  "mixed/replay.py",
  "mixed/wreplay.py",
  "mixed/oreplay.py",
  "mixed/dreplay.py",
  "broad/verify.py",
  "connected/verify.py",
  "facet/replay.py",
  "ledger/full.py",
  "branches80.py"
]
if __name__=='__main__':
    rows=[execute(('test',*s.split()),D,None)for s in JOBS]
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),round(sum(v['cpu_s']for v in rows),3))
