"""Price the maximum 37-link placements of each eligible 132+132 pair."""
from pathlib import Path
import sys,gzip,json,tempfile
P=Path(__file__).resolve().parent
R=P.parents[1]
sys.path.insert(0,str(R/'phase84/spectrum'))
import reverse
def run(k,d):
 reverse.build(d)
 reverse.here=P
 reverse.run(d,k)
 f=P/f'pairs{k}.gz';z=(d/f'f{k}').read_bytes()
 if '--record'in sys.argv:f.write_bytes(gzip.compress(z,mtime=0))
 else:assert gzip.decompress(f.read_bytes())==z
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
