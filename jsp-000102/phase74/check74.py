"""Read-only controls and cross-checks. Intensive enumerations are separate."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from checks import execute
JOBS=[('legacy','../phase66/native.py')]+[('review',*s.split())for s in [
 'canonical.py','decision.py','near129/ledger.py','direct/replay.py --ledger',
 'marked128/replay.py --ledger','high130/control.py','low/cert.py',
 'adjacent/test.py','adjacent/independent.py','walk/verify.py']]
if __name__=='__main__':
    result=[]
    for job in JOBS:
        result.append(execute(job,D,None))
        if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result,indent=1)+'\n')
    print(len(result),sum(x['cpu_s']for x in result))
