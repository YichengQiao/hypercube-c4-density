"""Pin all read-only source/input dependencies used by the row and catalogue replays."""
import argparse
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[2]
J=BASE/"jsp-000102"
def run():
    entries=['phase61/shore/'+n for n in ('refute.py','compact.py','ProofRow.lean','d3.txt.gz','d3.json','coverage.json','residual.txt.gz')]
    entries+=['phase59/triads/'+n for n in ('audit.py','decide.py','independent-words.txt.gz')]
    entries+=['phase59/decision/verify.py','phase57/spins/physical.py','phase57/canonical_key.py']
    sources=[J/e for e in entries]
    sources.append(BASE/'proof/q6_recheck/drat-trim.c')
    return {f.relative_to(BASE).as_posix():hashlib.sha256(f.read_bytes()).hexdigest() for f in sources}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    m=run();p=HERE/'parents.json'
    if args.record:p.write_text(json.dumps(m,indent=2)+'\n')
    else:assert m==json.loads(p.read_bytes())
    print('frozen parent inputs',len(m))

