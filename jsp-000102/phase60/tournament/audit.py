"""Independent 128-bit-slice audit of edge integrity, all squares and both role ledgers."""
import gzip
import hashlib
import json
from pathlib import Path
import time

here = Path(__file__).resolve().parent
def run():
    start = time.process_time()
    source = (here/'representatives.txt.gz').read_bytes()
    receipt = json.loads((here/'sieve.json').read_bytes())['checked']
    assert hashlib.sha256(source).hexdigest() == receipt['sha256_bank']
    vertices = sum(1<<(8*v) for v in range(128))
    masks = [sum(1<<(8*v) for v in range(128) if v&(1<<d)==0) for d in range(7)]
    ledger, tight = [], []
    for idx,line in enumerate(gzip.decompress(source).splitlines()):
        data = bytes.fromhex(line.split()[0].decode())
        assert len(data)==128
        word = int.from_bytes(data,'little')
        assert word & (vertices<<7) == 0
        s = [(word>>d)&vertices for d in range(7)]
        edges = [s[d]&masks[d] for d in range(7)]
        for d in range(7):
            assert s[d] == edges[d] | (edges[d]<<(8<<d))
            for j in range(d):
                assert not (edges[d]&edges[j]&(edges[d]>>(8<<j))&(edges[j]>>(8<<d)))
        weight = sum(e.bit_count() for e in edges)
        if not 296<=weight<=302: continue
        side = []
        for normal,mask in enumerate(masks):
            left = sum((e&mask).bit_count() for j,e in enumerate(edges) if j!=normal)
            right = weight-edges[normal].bit_count()-left
            side.append((min(left,right),max(left,right)))
        passed, all129 = [], []
        for h in range(7):
            other = [p for j,p in enumerate(side) if j!=h]
            dense = [(a,b) for a,b in other if b>=129]
            ordinary = [(a,b) for a,b in other if b<129]
            if not (len(dense)==3 and 246<=sum(side[h])<=264): continue
            if not all(b<=132 and a<=128 and a+b>=257 for a,b in dense):continue
            if not all(a+b>=253 for a,b in ordinary):continue
            passed.append(h)
            if all((a,b)==(128,129) for a,b in dense) and all((a,b)==(128,128) for a,b in ordinary):
                all129.append(h)
        if passed: ledger.append([idx,passed])
        if all129: tight.append([idx,all129])
    for records,key in ((ledger,'retained_sha256'),(tight,'cap129_sha256')):
        assert hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest() == receipt[key]
    assert idx+1==8254 and len(ledger)==761 and not tight
    print('Physical seven-cubes', idx+1, 'coordinate squares each',672,'retained classes',len(ledger),
          'heavy-axis roles',sum(len(t) for _,t in ledger),'tight classes',len(tight),'CPU',round(time.process_time()-start,4))
if __name__=='__main__':run()

