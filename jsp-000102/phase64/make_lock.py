"""Print or replace a SHA-256 manifest for the isolated core replay."""
from pathlib import Path
import hashlib,json,sys
D=Path(__file__).resolve().parent; P=D.parents[1]
old=['phase56/formal/'+n+'.lean' for n in ('WitnessData','Certificate','DirectionProfile','CubeGeometry','Thinning')]
old+=['phase63/global/layers107.cpp','phase63/localproof/maxima.cpp','phase63/nextfaces/high-five.json',
      'phase63/rank2/dual_check.py','phase63/rank2/count.json','phase63/rank2/dual-open.json.gz',
      'phase63/nextfaces/charts.json.gz','phase63/nextfaces/tested.json','phase63/nextfaces/both.json','phase63/nextfaces/remaining.json.gz',
      'phase63/transfer/caps.txt','phase63/transfer/audit.py','phase63/transfer/d3.json','phase63/transfer/d4.json']
paths={D.parent/f for f in old}
paths.update([D/'fixed/remaining.json.gz'])
paths.update((D/'census/terminal').glob('run-*.json'))
for directory in ('census','censuscheck'):
    paths.update(f for f in (D/directory).glob('*') if f.is_file() and f.suffix in ('.lean','.json','.gz','.py','.cpp','.txt'))
out={p.relative_to(P).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}
p=D/'core-lock.json'
if '--record' in sys.argv:p.write_text(json.dumps(out,indent=1)+'\n')
else:assert json.loads(p.read_bytes())==out
print(len(out),'inputs')
