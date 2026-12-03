"""Independent controls and receipt checks. Run on Linux."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=["../phase66/native.py","../phase85/witness.py","whole88.py","decision88.py","groups88.py","q4/summary.py","q6/verify6.py","ring/check.py","positive/build.py --search","arms/check.py","flat/audit.py","flat/placement.py","zero/test.py"]
if __name__=='__main__':
    rows=[execute(('test',*s.split()),D,None)for s in JOBS]
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(rows,indent=1)+'\n')
    print(len(rows),round(sum(v['cpu_s']for v in rows),3))
