"""Verify the inherited source and data byte digests used by the native batch."""
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sources={
 'phase80/facet':'rectangle.cpp single.cpp',
 'phase84/spectrum':'exact.json.gz',
 'phase85/q5':'remaining.txt.gz tables.json.gz local.py margin.py neighbors.py ledger.py alt.cpp seal.inc control.cpp',
 'phase86/q5':'pilot.py pass1.py',
 'phase86/links':'links.py path.py components.json cached.py lazy.py three.inc visit.inc',
}
def check_sources(record=False):
 out={}
 for path,names in sources.items():
    for n in names.split():
        p=path+'/'+n
        x=(ROOT/p).read_bytes()if n.endswith('.gz')else (ROOT/p).read_text(encoding='utf-8').encode('utf-8')
        out[p]=hashlib.sha256(x).hexdigest()
 f=HERE/'dependencies.json'
 if record:f.write_text(json.dumps(out,indent=1)+'\n')
 else:assert out==json.loads(f.read_text())
if __name__=='__main__':
 if not __debug__:raise ValueError()
 check_sources('--record'in sys.argv)
