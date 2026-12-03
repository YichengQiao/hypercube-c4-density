"""Rebuild the monochromatic-character tests and root-17 affine orbits geometrically."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import hashlib
import json
import sys
import time

HERE = Path(__file__).resolve().parent
ARCH = HERE.parents[1]
EXT = HERE.parent / "extension"
INPUTS = {
    "far": ARCH / "phase63/transfer/caps.txt",
    "root": ARCH / "phase64/census/facet302.json",
    "near": ARCH / "phase64/census/conditional-prices.json.gz",
    "labels": EXT / "root17-allowed.txt.gz",
    "end": EXT / "proof17.json",
}


def lift(v, axes):
    return sum(((v >> i) & 1) << a for i, a in enumerate(axes))


def parity(x):
    return x.bit_count() % 2


def verify_price_symmetry(tables):
    for d,t in enumerate(tables,1):
        n = 1 << d
        maps = [[x ^ (1 << i) for x in range(n)] for i in range(d)]
        for i in range(d-1):
            m = 3 << i
            maps.append([x ^ m if (x&m).bit_count() == 1 else x for x in range(n)])
        for f in maps:
            chunks = [[sum((1 << f[k+j]) for j in range(min(8,n-k)) if q>>j&1)
                       for q in range(256)] for k in range(0,n,8)]
            if n <= 8:
                assert all(t[w] == t[chunks[0][w]] for w in range(len(t)))
            else:
                lo,hi = chunks
                assert all(t[w] == t[lo[w&255] | hi[w>>8]] for w in range(len(t)))


def edge_list(n):
    return [(x, x | (1 << i)) for i in range(n) for x in range(1 << n) if not x >> i & 1]


def max_far(caps, axes, chi):
    """All 14 holes on side zero; translating a bit of chi exchanges sides."""
    sub = sum(((chi >> a) & 1) << i for i, a in enumerate(axes))
    size = len(axes)

    @cache
    def local(side):
        slots = [j for j in range(1 << size) if parity(j & sub) == side]
        vals = {(0, 0)}
        for j in slots:
            vals |= {(t + 1, w + (1 << j)) for t, w in vals if t < 14}
        best = [-10**6] * (len(slots) + 1)
        for t, w in vals:
            best[t] = max(best[t], caps[size-1][w])
        return best

    value = [0] + [-10**6] * 14
    for x in range(64):
        if x & sum(1 << a for a in axes):
            continue
        cell = local(parity(x & chi))
        value = [max(value[t-q]+cell[q] for q in range(min(t, len(cell)-1)+1)) for t in range(15)]
    return value[-1]


def root_graph():
    words = json.loads(INPUTS["root"].read_bytes())["classes"][17][:7]
    edges = frozenset(e for j, e in enumerate(edge_list(7)) if words[j//64] >> (j%64) & 1)
    assert [w.bit_count() for w in words] == [42]*3+[46]*3+[38]
    return edges


def symmetries(edges):
    # Light directions with different edge counts cannot be permuted; heavy is unique.
    result = []
    heavy = {x for x in range(64) if (x,x+64) in edges}
    for p,q in product(permutations(range(3)),permutations(range(3,6))):
        perm = [lift(x, (*p,*q,6)) for x in range(128)]
        for offset in range(128):
            if {perm[x]^ (offset % 64) for x in heavy} != heavy:
                continue
            f = [v ^ offset for v in perm]
            if all(tuple(sorted((f[x],f[y]))) in edges for x,y in edges):
                result.append(((*p,*q,6), offset, tuple(v%64 for v in f[:64])))
    return result


def conditional(edges, tables):
    e4 = edge_list(4)
    transforms = []
    for p in permutations(range(3)):
        for b in range(16):
            f = [lift(x, (*p,3)) ^ b for x in range(16)]
            transforms.append(([e4.index(tuple(sorted((f[x],f[y])))) for x,y in e4], f))
    charts = []
    for tri in combinations(range(6), 3):
        active = sum(1 << a for a in tri)
        cut = []
        for base in range(64):
            if base & active:
                continue
            cub = [base | lift(x, (*tri,6)) for x in range(16)]
            present = [j for j,(x,y) in enumerate(e4) if (cub[x],cub[y]) in edges]
            labels = [(sum(1 << emap[j] for j in present), f) for emap, f in transforms]
            key, f = min(labels)
            # f maps old chart to canonical, so the table bit f[i] reflects a hole at cub[i].
            cut.append((tables[key], [(cub[x], f[x] % 8) for x in range(8)]))
        charts.append((tri,cut))
    return charts


def run():
    caps = [list(map(int, line.split())) for line in INPUTS["far"].read_bytes().splitlines()]
    assert [len(q) for q in caps] == [4,16,256,65536]
    verify_price_symmetry(caps)
    # Translation and axis permutation invariance allow caching by dimension and
    # the number of retained character bits. A nonzero outside bit balances the cells.
    @cache
    def up(d, inside, outside):
        axes = tuple(range(d))
        return max_far(caps, axes, (1 << inside)-1 | (int(outside) << d))

    rejections = {}
    weights = (43,43,43,39,39,39)
    for c in range(1,64):
        deficits = []
        for d in range(1,5):
            for axes in combinations(range(6),d):
                s = sum(1 << a for a in axes)
                cap = up(d, (s&c).bit_count(), bool(c&~s))
                deficits.append((sum(weights[a] for a in axes) - cap, axes))
        gap, a = max(deficits)
        if gap > 0:
            rejections[c] = [list(a),gap]
    open_chi = sorted(set(range(1,64)) - rejections.keys())
    assert open_chi == [59,61,62]

    def sides(w):
        return [(c, parity(c & ((w&-w).bit_length()-1))) for c in open_chi
                if len({parity(c&x) for x in range(64) if w>>x&1}) == 1]

    edges = root_graph()
    group = symmetries(edges)
    assert len(group) == 6
    transforms = [f for _,_,f in group]
    database = {}
    for line in gzip.decompress(INPUTS["labels"].read_bytes()).splitlines():
        root, word, gap = line.split()
        w = int(word, 16)
        assert root == b'17' and w.bit_count()==14 and w not in database
        (view,) = sides(w)
        database[w] = (int(gap),view)
    orbit_hist = Counter()
    counts = Counter(v for _,v in database.values())
    six = set(product(open_chi,range(2)))
    assert set(counts) == six
    seen = set()
    reps = []
    terminals = {int(row[1],16):row[0] for row in json.loads(INPUTS["end"].read_bytes())["checked"]["rows"]}
    terms = {}
    for w, (gap,view) in database.items():
        if w in seen:
            continue
        pos = [x for x in range(64) if w>>x&1]
        orb = {sum(1 << f[x] for x in pos) for f in transforms}
        assert not seen & orb and {database[v] for v in orb} == {(gap,side) for side in six}
        seen |= orb
        reps.append((min(orb),gap))
        orbit_hist[gap] += 1
        if gap:
            assert min(orb) in terminals
            terms[terminals[min(orb)]] = min(orb)
    assert seen == set(database) and orbit_hist == {0:3641,1:2}

    ct = {r[0]:r[1:] for r in json.loads(gzip.decompress(INPUTS["near"].read_bytes()))}
    charts = conditional(edges, ct)
    def test_word(w):
        return [sum(table[sum(((w>>address)&1) << bit for address,bit in p)] for table,p in parts)
                -85-sum(weights[a] for a in tri) for tri,parts in charts]
    assert all(min(test_word(w)) == gap for w,gap in reps)
    geom = {}
    for j,w in sorted(terms.items()):
        margins = test_word(w)
        assert min(margins) == database[w][0] == 1
        geom[str(j)] = dict(mask=hex(w),sites=[x for x in range(64) if w>>x&1],view=sides(w),margins=margins)
    return dict(inputs={k:hashlib.sha256(v.read_bytes()).hexdigest() for k,v in INPUTS.items()},
                far_exclusions=rejections,exceptional=open_chi,
                stabilizer=[dict(permutation=p,translation=b) for p,b,f in group],
                views=[[c,b,n] for (c,b),n in sorted(counts.items())],
                gap_orbits=orbit_hist,orbit_partition_tests=20*len(reps),terminals=geom)


if __name__ == "__main__":
    start=time.process_time()
    result=json.loads(json.dumps(run()))
    receipt=HERE/"checked.json"
    cost=round(time.process_time()-start,3)
    if "--record" in sys.argv:
        receipt.write_text(json.dumps(dict(checked=result,cpu_s=cost),indent=1)+"\n")
    else:
        assert json.loads(receipt.read_bytes())["checked"] == result
    print("60 excluded, six charts, 3643 orbits, two slack-one boards; CPU seconds",cost)
