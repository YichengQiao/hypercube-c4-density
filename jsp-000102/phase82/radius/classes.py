"""Canonicalize a 55-face syndrome under translations and coordinate permutations of Q8."""
from collections import Counter
from itertools import groupby, permutations, product


def key(switches):
    faces = set()
    for x, y in switches:
        direction = x ^ y
        assert direction.bit_count() == 1 and 0 <= x < y < 256
        for i in range(8):
            other = 1 << i
            if other != direction:
                axes = direction | other
                faces.symmetric_difference_update({(x & ~axes, axes)})
    assert len(faces) == 55
    corners = Counter(v for x, a in faces for b in [a & -a] for v in (x, x ^ b, x ^ a, x ^ b ^ a))
    best, witness = None, None
    for origin, degree in corners.items():
        if degree != max(corners.values()):
            continue
        shifted = [((x ^ origin) & ~a, a) for x, a in faces]
        codes = [tuple(sorted((x.bit_count(), 0 if a >> i & 1 else 1 + (x >> i & 1))
                              for x, a in shifted)) for i in range(8)]
        groups = [list(g) for _, g in groupby(sorted(range(8), key=codes.__getitem__), key=codes.__getitem__)]
        for ordering in product(*(permutations(group) for group in groups)):
            axes = [i for block in ordering for i in block]
            image = {v: sum((v >> i & 1) << j for j, i in enumerate(axes)) for f in shifted for v in f}
            candidate = tuple(sorted((image[x] << 8) | image[a] for x, a in shifted))
            if best is None or candidate < best:
                best, witness = candidate, [origin, axes]
    return best, witness

def chart(w):
    return key([(e//8,(e//8)^(1<<(e%8)))for e in w])[0]

def compute():
    from pathlib import Path
    import gzip,json,sys
    tab=json.loads(gzip.decompress(Path('pilot.json.gz').read_bytes()))
    K={};short=[]
    for v,a,b,k,trace in tab['results']:
        for typ,*w in trace:
            if typ!='word': continue
            f=chart(w);assert min(sum(x>>i&1 for x in f)for i in range(8))==v
            if len(w)==21: short.append((f,w))
            if f not in K or (len(w),w)<(len(K[f][1]),K[f][1]): K[f]=[v,w]
    print(Counter((v,len(w))for v,w in K.values()),'short',[(w,len(K[f][1]))for f,w in short])
    words=[w for v,w in sorted(K.values())]
    assert all(len(w)==19 for w in words)
    name=Path("words.json")
    if "--record" in sys.argv: name.write_text(json.dumps(words))
    else: assert words==json.loads(name.read_text())
if __name__=='__main__':compute()
