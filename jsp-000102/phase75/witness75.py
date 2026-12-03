"""Reconstruct the vertex switching from the original edge list."""
import json
from pathlib import Path
D=Path(__file__).resolve().parent
def extract():
    data=json.loads((D.parents[1]/'verification/q8_odd_square_682.json').read_bytes())
    edges=set(tuple(e)for e in data['edges'])
    assert len(edges)==len(data['edges'])==682
    gauges=[False]
    for y in range(1,256):
        x=y&(y-1)
        gauges.append(gauges[x]^((x,y)in edges))
    physical=set()
    for i in range(8):
        for x in range(256):
            y=x^(1<<i)
            if x<y and (gauges[x]^gauges[y]^((x%2**i).bit_count()%2==1)):
                physical.add((x,y))
    assert physical==edges
    word=hex(sum(1<<x for x,p in enumerate(gauges)if p))
    print('682 original edges, gauge word',word)
    assert word in (D/'Witness75.lean').read_text(encoding='utf-8')
if __name__=='__main__':extract()
