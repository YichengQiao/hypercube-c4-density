"""Lock the imported native sources and mathematical inputs outside this directory."""
from pathlib import Path
import json,hashlib,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
def check(record=False):
 names=set(json.loads((ROOT/'phase86/batch/dependencies.json').read_text()))
 names.update(f'phase73/atlas/u{i}.gz'for i in range(18,22))
 names.update(f'phase64/census/atlas{i}.json.gz'for i in (131,132))
 names.add('phase74/near129/atlas.gz')
 names.update('phase85/q5/'+p for p in ('adjacent.cpp','local.cpp','price.cpp'))
 names.update('phase87/other3/'+p for p in ('joint.py','joint.cpp','both.py','setup.py'))
 names.update('phase87/q1/'+p for p in ('engine.py','prep.py','cross.py'))
 names.update('phase86/batch/'+p for p in ('dependencies.json','run.py','locks.py','focus.py'))
 data={}
 for name in sorted(names):
    raw=(ROOT/name).read_bytes()
    if not name.endswith('.gz'):raw=raw.replace(b'\r\n',b'\n')
    data[name]=hashlib.sha256(raw).hexdigest()
 p=HERE/'dependencies.json'
 if record:p.write_text(json.dumps(data,indent=2)+'\n')
 else:assert data==json.loads(p.read_text())
if __name__=='__main__':check('--record'in sys.argv)
