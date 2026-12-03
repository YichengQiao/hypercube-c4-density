"""Controls and independent mixed search. The near/far scans have a separate replay."""
import json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[('legacy','../phase66/native.py')]+[('test',*s.split())for s in [
    'witness75.py','construct/verify.py','construct/arms.py','construct/check_proofs.py',
    'distance/distance.py','distance/control.py','near/ledger.py','near/inspect75.py',
    'global/check.py','global/counter.py','global/forest.py','decision75.py',
    'mixed/check.py','mixed/direct.py 120']]
if __name__=='__main__':
    r=[]
    for task in JOBS:
        r.append(execute(task,D,None))
        if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(r,indent=1)+'\n')
    print(len(r),round(sum(v['cpu_s']for v in r),3))
