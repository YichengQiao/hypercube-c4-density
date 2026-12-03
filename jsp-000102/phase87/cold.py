"""Independent controls and receipt checks. Run on Linux."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=["positive/build.py --search","prior/replay.py --sample","q1/audit.py","../phase66/native.py","../phase85/witness.py","whole87.py","groups87.py",
      "retries.py","prior/replay.py --summary","prior/examples.py","q1/summary.py","q3/verify.py","even/replay.py"]
if __name__=='__main__':
    rows=[execute(('test',*s.split()),D,None)for s in JOBS]
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),round(sum(v['cpu_s']for v in rows),3))
