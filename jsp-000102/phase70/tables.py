"""Render the endpoint and signed-transport inputs of the two Lean modules."""
import argparse
import gzip
import itertools
import json
from pathlib import Path

D = Path(__file__).resolve().parent


def read(path):
    return json.loads(gzip.decompress((D/path).read_bytes()))['checked']


def development(mask):
    for i, seed in enumerate([0x71880e0000118, 0x118600180061880]):
        source = [x for x in range(64) if seed >> x & 1]
        goal = [x for x in range(64) if mask >> x & 1]
        for p in itertools.permutations(range(6)):
            image = [sum(((x >> a) & 1) << b for a,b in enumerate(p)) for x in source]
            for u in goal:
                t = u ^ image[0]
                if all(mask >> (x ^ t) & 1 for x in image):
                    return [i,t,*p]
    raise ValueError(mask)


def tables():
    positive = []
    for r in read('balanced.json.gz')['charts']:
        if not r['sat']:
            continue
        h = int(r['holes'],16)
        words = [0]*7
        for x,y in r['evidence']:
            words[(x^y).bit_length()-1] |= (1<<x) | (1<<y)
        positive.append([h,*r['q'],*words,r['periods'][0],*development(h)])
    assert len(positive) == 20
    trace = read('near/transports.json.gz')
    used = sorted({t[0] for t in trace['transports']})
    index = {j:i for i,j in enumerate(used)}
    proofs = [trace['proofs'][j] for j in used]
    keys = [[int(h,16),*q] for _,_,h,q,_ in proofs]
    assert len(keys)==len(set(map(tuple,keys)))==720
    assert [k for k,r in zip(keys,proofs) if r[4]] == [p[:7] for p in positive]
    lookup = {m:read(f'../phase69/middle/rows-{m}.json.gz')['rows'] for m in (39,40,41)}
    rows = []
    for (m,k),(j,p,t) in zip(trace['nodes'],trace['transports'],strict=True):
        _,h,*q=lookup[m][k]
        rows.append([int(h,16),*q,index[j],t,*map(int,p)])
    assert len(rows)==8724
    return {'positive.txt':positive,'charts70.txt':keys,'rows70.txt':rows}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--record', action='store_true')
    record = ap.parse_args().record
    for name,rows in tables().items():
        data = ''.join(' '.join(map(str,r))+'\n' for r in rows).encode()
        if record:
            (D/name).write_bytes(data)
        assert (D/name).read_bytes() == data, name
        print(name,len(rows))
