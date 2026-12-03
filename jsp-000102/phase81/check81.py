"""Independent controls and receipt checks. Run on Linux."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[
  "../phase66/native.py",
  "../phase75/witness75.py",
  "../phase80/whole.py",
  "decision81.py",
  "eleven/replay.py",
  "axis/replay.py",
  "five/replay.py --geometry",
  "peel/check.py",
  "seven/audit.py",
  "seven/spins.py",
  "seven/spins.py --flat",
  "q4/replay.py"
]
if __name__=='__main__':
    rows=[execute(('test',*s.split()),D,None)for s in JOBS]
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),round(sum(v['cpu_s']for v in rows),3))
