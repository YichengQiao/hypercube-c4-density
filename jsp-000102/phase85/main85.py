"""Compile the single-file theorem in a fresh directory."""
import argparse,shutil,subprocess,tempfile,json,hashlib
from pathlib import Path
import bundle85 as standalone
from bundle85 import build76
p=argparse.ArgumentParser()
p.add_argument('--lean',default='lean')
p.add_argument('--receipt',type=Path)
o=p.parse_args()
lean=str(Path(shutil.which(o.lean)).resolve())
v=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.19.0,' in v and '6caaee842e94' in v,v
b=standalone.assemble()
assert b==(standalone.D/'Standalone.lean').read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    (d/'Standalone.lean').write_bytes(b)
    r=build76.prev.build(lean,d,'Standalone')
assert len(r['axioms'])==len(standalone.SHOW) and all(('[propext, Classical.choice, Quot.sound]' in s or '[propext, Quot.sound]' in s or '[propext]' in s) for s in r['axioms']),r
t=json.dumps(dict(version=v,sha256=hashlib.sha256(b).hexdigest(),**r),indent=2)
if o.receipt:o.receipt.write_bytes((t+'\n').encode())
print(t)
