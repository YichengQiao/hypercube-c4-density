"""Compute axis-pair parity from every physical square of every ledger signature."""
import argparse
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
PAIRS = list(combinations(range(8), 2))
EDGES = [(x, y) for x, y in combinations(range(256), 2) if (x ^ y).bit_count() == 1]
INDEX = {edge: i for i, edge in enumerate(EDGES)}


def encode(edges):
    return sum(1 << INDEX[tuple(sorted(edge))] for edge in edges)


def mask(x, i):
    return encode([(x, x ^ (1 << i))])


# Generate a physical face from its opposite vertices at distance two and deduplicate.
def square_table():
    tables = {pair: set() for pair in PAIRS}
    for x, y in combinations(range(256), 2):
        if (x ^ y).bit_count() != 2:
            continue
        i, j = (k for k in range(8) if (x ^ y) & (1 << k))
        mids = [x ^ (1 << i), x ^ (1 << j)]
        tables[i, j].add(encode([(x, u) for u in mids] + [(u, y) for u in mids]))
    assert len(INDEX) == 1024 and all(len(row) == 64 for row in tables.values())
    return [sorted(tables[pair]) for pair in PAIRS]


def even_counts(graph, table):
    return [sum((graph & f).bit_count() % 2 == 0 for f in block) for block in table]


def cut(counts):
    result = [0] * 8
    for (i,j), k in zip(PAIRS, counts):
        if i == 0:
            result[j] = k % 2
    assert all((result[i] ^ result[j]) == k%2 for (i,j), k in zip(PAIRS, counts))
    return result


def run():
    table = square_table()
    baseline = encode((x, y) for x, y in EDGES if (x & ((x ^ y)-1)).bit_count() % 2 == 0)
    assert even_counts(baseline, table) == [0]*28
    for i in range(8):
        assert sum(even_counts(baseline ^ mask(0, i), table)) == 7
        assert min(sum(a := cut(even_counts(baseline ^ mask(0, i), table))), 8-sum(a)) == 1
    raw = gzip.decompress((HERE.parent/'ledger/remaining.txt.gz').read_bytes())
    counts = {}
    partitions = {}
    admitted = []
    rejected = []
    cuts = []
    sample = {}
    axes = [encode((x,y) for x,y in EDGES if x^y == 1<<i) for i in range(8)]
    for row, text in enumerate(raw.splitlines()):
        repairs = [divmod(int(t), 8) for t in text.split()]
        assert len(set(repairs)) == len(repairs) == 15 and all(not x & (1<<i) for x,i in repairs)
        g = baseline ^ encode((x,x^(1<<i)) for x,i in repairs)
        d = even_counts(g, table)
        assert sum(d) == 53
        part = cut(d)
        p = sum(part)
        k = min(p, 8-p)
        counts[k] = counts.get(k, 0) + 1
        weights = [(g & axis).bit_count() % 2 for axis in axes]
        assert all((weights[i]^weights[j]) == d[l]%2 for l,(i,j) in enumerate(PAIRS))
        partitions[sum(weights)] = partitions.get(sum(weights),0)+1
        cuts.append(sum((v%2)<<l for l,v in enumerate(d)).to_bytes(4,'little'))
        (admitted if k==1 else rejected).append(row)
        if row==353:
            sample = {'index':row,'axis_pair_counts':d,'partition_from_direction_0':part,
                      'reference_graph_direction_parities':weights}
            # A vertex switch changes every directional parity while preserving every physical face parity.
            moved = g ^ sum(mask(83, i) for i in range(8))
            assert even_counts(moved, table) == d
            assert [(moved & axis).bit_count()%2 for axis in axes] == [1-x for x in weights]
    assert len(cuts)==3521 and counts=={1:560,3:2961}
    digest=lambda b:hashlib.sha256(b).hexdigest()
    return {'ledger_text_sha256':digest(raw),'physical_squares_per_row':1792,
            'physical_face_tests':1792*len(cuts),'cut_matrix_sha256_u32le':digest(b''.join(cuts)),
            'classes_by_smaller_parity_part':counts,'classes_by_baseline_odd_directions':partitions,
            'row_353':sample,'compatible_A_row_indices':admitted,
            'incompatible_A_indices_sha256_ascii_lines':digest(''.join(f'{r}\n' for r in rejected).encode())}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    start=time.process_time()
    result=json.loads(json.dumps(run()))
    out=HERE/'result.json'
    if args.record:
        out.write_text(json.dumps({'checked':result,'record_cpu_seconds':time.process_time()-start},
                                  indent=1)+'\n')
    assert json.loads(out.read_bytes())['checked']==result
    print(result['classes_by_smaller_parity_part'],result['classes_by_baseline_odd_directions'],
          'row 353:',result['row_353']['partition_from_direction_0'],
          f'{time.process_time()-start:.3f} CPU seconds')
