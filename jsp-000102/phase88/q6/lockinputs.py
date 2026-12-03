"""Bind published inputs. Text hashes use UTF-8/LF and archives use raw bytes."""
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
def check(record=False):
 if not __debug__:raise ValueError("assertions required")
 old=json.loads((J/'phase86/batch/dependencies.json').read_text())
 names=set(old)
 for d,v in {
  'phase85/q5':'local.cpp price.cpp adjacent.cpp joint.cpp',
  'phase86/batch':'dependencies.json run.py focus.py locks.py',
  'phase87/q1':'prep.py sieve.py',
  'phase87/q3':'turbo.py fast.py fast.inc groups.py',
 }.items():names.update(d+'/'+p for p in v.split())
 table={}
 for name in sorted(names):
  p=J/name
  a=p.read_bytes()if p.suffix=='.gz'else p.read_text(encoding='utf8').encode()
  table[name]=hashlib.sha256(a).hexdigest()
 assert all(table[k]==v for k,v in old.items())
 f=HERE/'dependencies.json'
 if record:f.write_text(json.dumps(table,indent=1)+'\n')
 else:assert table==json.loads(f.read_text())
if __name__=="__main__":check('--record' in sys.argv)
