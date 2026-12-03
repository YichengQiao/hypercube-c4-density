"""Independent controls and receipt checks. Run on Linux."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[
  "../phase66/native.py",
  "../phase85/witness.py",
  "../phase80/whole.py",
  "decision86.py",
  "whole86.py",
  "groups.py",
  "small/verify.py . --summary",
  "small/tails.py",
  "five/verify.py --ledger",
  "seven/replay.py --summary",
  "links/ledger86.py",
  "batch/control.py --focus",
  "batch/summary.py"
]
if __name__=='__main__':
    rows=[execute(('test',*s.split()),D,None)for s in JOBS]
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),round(sum(v['cpu_s']for v in rows),3))
