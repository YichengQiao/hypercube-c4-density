"""Reduce physical least-direction words up to the full isometry group."""
from roots import *
from collections import Counter
import struct
def run(src,output):
    t=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'canon'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',J/'phase64/census/canon.cpp','-o',exe],check=True)
        blob=gzip.decompress(src.read_bytes())
        r=subprocess.run([exe],input=blob,capture_output=True,check=True)
    words=[list(map(int,row.split())) for row in r.stdout.splitlines()]
    assert sum(row[-1]for row in words)==blob.count(b'\n')
    C=Counter()
    for row in words:
        s=tuple(sorted(k.bit_count()for k in row[:6]))
        assert sum(s)==130 and 46080%row[6]==0
        C[s]+=1
    packed=b''.join(struct.pack('<8I',*row)for row in words)
    output.write_bytes(gzip.compress(packed,mtime=0,compresslevel=3))
    print('inputs',hashlib.sha256(blob).hexdigest(),'canonical',hashlib.sha256(packed).hexdigest(),len(words),sum(q[-2]for q in words))
    print(sorted(C.items()),round(cpu()-t,3))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
