"""Sieve individual physical Q7 layers by the 20 physical four-cell alternatives."""
from collections import Counter
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
BANK = HERE / "representatives.txt.gz"

def run():
    start = time.process_time()
    codes = [(x,y,z) for x,y,z in itertools.product(range(4), repeat=3) if x+y+z <= 3]
    # This independently enumerates sizes, without introducing deficits.
    direct = {(a,b,c,d) for a in range(129,133) for b,c,d in itertools.product(range(125,129),repeat=3)
              if a+b+c+d == 513}
    assert direct == {(129+x+y+z,128-x,128-y,128-z) for x,y,z in codes}
    hits = {tuple(sorted(row)) for a,b,c,d in direct for row in ((a,b),(a,c))}
    misses = {tuple(sorted(row)) for a,b,c,d in direct for row in ((c,d),(b,d))}
    assert len(codes) == 20 and len(hits & misses) == 0
    lower = [[x for x in range(128) if not (x >> i) & 1] for i in range(7)]
    rows = gzip.decompress(BANK.read_bytes()).splitlines()
    stats = Counter()
    by_weight = {}
    retained = []
    cap129 = []
    for idx,line in enumerate(rows):
        g = bytes.fromhex(line.split()[0].decode())
        assert len(g) == 128 and max(g) < 128
        deg = [a.bit_count() for a in g]
        w = sum(deg)//2
        pairs = []
        for i,vertices in enumerate(lower):
            direction = sum((g[v] >> i) & 1 for v in vertices)
            half = (sum(deg[v] for v in vertices)-direction)//2
            pairs.append(tuple(sorted((half,w-direction-half))))
        assert sum(sum(pair) for pair in pairs) == 6*w and max(max(z) for z in pairs) <= 132
        by_weight.setdefault(str(w),Counter())['bank'] += 1
        stats['bank'] += 1
        if not 296 <= w <= 302:
            continue
        stats['weight'] += 1
        by_weight[str(w)]['weight'] += 1
        coarse, exact, narrow = [],[],[]
        for h in range(7):
            light = [p for j,p in enumerate(pairs) if j != h]
            if sum(a < 129 <= b for a,b in light) != 3 or sum(b<129 for a,b in light) != 3:
                continue
            coarse.append(h)
            if not (all(p in hits or p in misses for p in light) and 246 <= sum(pairs[h]) <=264):
                continue
            exact.append(h)
            if all(p in ((128,128),(128,129)) for p in light):
                assert (w,w-sum(pairs[h])) in ((298,49),(299,44),(300,39))
                narrow.append(h)
        for field,choices in (('three_hit',coarse),('twenty',exact),('max129',narrow)):
            if choices:
                stats[field] += 1
                stats[field+'_roles'] += len(choices)
                by_weight[str(w)][field] += 1
        if exact:
            retained.append([idx,exact])
        if narrow:
            cap129.append([idx,narrow])
    assert len(rows)==8254
    def pairhash(records):
        return hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest()
    result = {'size':len(rows),'sha256_bank':hashlib.sha256(BANK.read_bytes()).hexdigest(),
              'stats':dict(stats),'by_weight':by_weight,'hit_rows':sorted(hits),'miss_rows':sorted(misses),
              'retained_sha256':pairhash(retained),'cap129_sha256':pairhash(cap129),
              'first_20_survivors':retained[:20],'first_20_cap129':cap129[:20]}
    return json.loads(json.dumps(result)),round(time.process_time()-start,5)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--record',action='store_true')
    args = parser.parse_args()
    result,cpu = run()
    out = HERE/'sieve.json'
    if args.record:
        out.write_text(json.dumps({'checked':result,'cpu_seconds':cpu},indent=2)+'\n')
    else:
        assert result == json.loads(out.read_text())['checked']
    print(result['stats'],cpu)

