"""Regenerate explicit transfer witnesses using independent physical geometry."""
from pathlib import Path
from replay import P,cpu
from collections import Counter
import gzip,sys,json,hashlib,subprocess
def sha(data):return hashlib.sha256(data).hexdigest()
def main(d,record):
    start=cpu()
    info=json.loads((P/'full.json').read_bytes())['checked']['distinct']
    assert info['short']['rows']==0
    data=(d/'move').read_bytes()
    assert sha(data)==info['move']['sha256']
    subprocess.run(['g++','-O3','-std=c++20',P/'witness.cpp','-o',d/'witness'],check=True)
    raw=subprocess.check_output([d/'witness'],input=data,timeout=20)
    lines=raw.splitlines()
    assert len(lines)==info['move']['rows']
    o=dict(rows=len(lines),sha256=sha(raw),
            lengths=Counter(str(len(s.split())-1)for s in lines),
            losses=Counter(str(int(s.split()[0]))for s in lines))
    f=P/'witness.json';z=P/'moves.txt.gz'
    if record:
        z.write_bytes(gzip.compress(raw,mtime=0))
        f.write_text(json.dumps(dict(checked=o,cpu_s=cpu()-start),indent=2)+'\n')
    assert raw==gzip.decompress(z.read_bytes())
    assert o==json.loads(f.read_bytes())['checked']
    print(o,cpu()-start)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    main(Path(sys.argv[1]).resolve(),'--record' in sys.argv)

