"""Audit all four and five-hole labelled sets, real witnesses and four archived DRAT files.

No SAT solver is needed. Run python3 -B inputs.py on Linux with gcc.
"""
import argparse
import collections
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
sys.path.insert(0, str(JSP / 'phase63/nextfaces'))
from slots import dimacs, formula


def sha(data):
    return hashlib.sha256(data).hexdigest()


def all_masks(k, prices, cutoff):
    # Reserve one 16-bit digit for each actual four-face. Every vertex
    # contributes at most one bit to each of five digits.
    local = [0] * 32
    for fixed in range(5):
        for sign in range(2):
            sites = [x for x in range(32) if x >> fixed & 1 == sign]
            for index, x in enumerate(sites):
                local[x] |= 1 << (16 * (2 * fixed + sign) + index)
    hits = {}
    hist = collections.Counter()
    for sites in itertools.combinations(range(32), k):
        packed = sum(local[x] for x in sites)
        total = 0
        for _ in range(10):
            total += prices[packed & 65535]
            packed >>= 16
        bound = min(total // 4, 80 + 5 * k, 100 + k, 112)
        hist[bound] += 1
        if bound >= cutoff:
            hits[sum(1 << x for x in sites)] = bound
    assert sum(hist.values()) == math.comb(32, k)
    return hits, sorted(map(list, hist.items()))


def images(word):
    points = [x for x in range(32) if word >> x & 1]
    answer = set()
    for perm in itertools.permutations(range(5)):
        moved = [sum(1 << perm[i] for i in range(5) if x >> i & 1) for x in points]
        for t in range(32):
            answer.add(sum(1 << (x ^ t) for x in moved))
    return answer


def check_witness(row, words):
    holes = int(row['mask'], 16)
    slots = [(x, y) for x, y in itertools.combinations(range(32), 2) if (x ^ y).bit_count() == 1]
    chosen = {(x + shift, y + shift) for shift, word in zip((0, 32), words)
              for index, (x, y) in enumerate(slots) if word >> index & 1}
    horizontal = len(chosen)
    chosen.update((x, x + 32) for x in range(32) if not holes >> x & 1)
    hist = [0] * 5
    for i, j in itertools.combinations(range(6), 2):
        a, b = 1 << i, 1 << j
        for x in range(64):
            if not x & (a | b):
                square = [(x, x + a), (x, x + b), (x + a, x + a + b), (x + b, x + a + b)]
                hist[sum(e in chosen for e in square)] += 1
    assert sum(hist) == 240 and hist[4] == 0
    return horizontal, hist


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + children.ru_utime + children.ru_stime


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    start = cpu()
    files = [JSP / 'phase63/transfer/caps.txt', HERE / 'refined.json', HERE / 'prisms.json']
    prices = list(map(int, files[0].read_bytes().splitlines()[-1].split()))
    assert len(prices) == 65536
    four = [max(v for m, v in enumerate(prices) if m.bit_count() == k) for k in range(17)]
    assert four[:6] == [32, 36, 40, 42, 44, 44]
    assert all(v <= 36 + 2 * k for k, v in enumerate(four))
    rows = json.loads(files[1].read_bytes())['checked']['rows']
    logs = json.loads(files[2].read_bytes())['checked']['attempts']
    checked = {'source_sha256': {f.name: sha(f.read_bytes()) for f in files},
               'Q4_max_by_holes': four, 'four_axis_cap_with_12_holes': 4 * 36 + 2 * 12}
    operations = []
    for k, threshold in [(4, 99), (5, 101)]:
        hits, hist = all_masks(k, prices, threshold)
        claimed = {int(r['mask'], 16): r for r in rows if r['holes'] == k}
        expanded = {}
        audit = []
        for mask, row in sorted(claimed.items()):
            orbit = images(mask)
            anchored = {m for m in orbit if m & 1}
            assert min(anchored) == mask and len(anchored) == row['anchored_labels']
            assert orbit.isdisjoint(expanded) and all(hits.get(m) == row['estimate'] for m in orbit)
            expanded.update(dict.fromkeys(orbit, row['estimate']))
            yes, = [a for a in row['attempts'] if a['status'] is True]
            horizon, face_hist = check_witness(row, [int(x, 16) for x in yes['boards']])
            assert horizon == yes['k'] == (100 if k == 4 else 101)
            no = [a for a in row['attempts'] if a['status'] is False]
            assert [a['k'] for a in no] == list(range(row['estimate'], horizon, -1))
            for a in no:
                operations.append((HERE / a['proof'], mask, a['k'], a['hash']))
            audit.append([hex(mask), len(orbit), row['estimate'], horizon, face_hist])
        assert expanded == hits
        checked[f'{k}_holes'] = dict(total=math.comb(32, k), hist=hist, candidate_count=len(hits), cases=audit)
    assert len(operations) == 2 and len(checked['5_holes']['cases']) == 7
    for tag, record in sorted(logs.items()):
        if record['status'] is False:
            m, target = tag.split('-')
            operations.append((HERE / 'prism-proofs' / (tag + '.drat.gz'), int(m, 16), int(target), record['sha']))
    assert len(operations) == 4
    portals = []
    checker = JSP.parent / 'proof/q6_recheck/drat-trim.c'
    checked['checker_sha256'] = sha(checker.read_bytes())
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        subprocess.run(['gcc', '-O2', checker, '-o', tmp / 'check'], check=True, capture_output=True)
        for path, mask, target, digest in operations:
            n, cs, edge_order = formula(mask, target)
            raw = dimacs(n, cs)
            assert sha(raw) == digest and len(edge_order) == 80
            packed = path.read_bytes()
            (tmp / 'problem.cnf').write_bytes(raw)
            (tmp / 'witness').write_bytes(gzip.decompress(packed))
            res = subprocess.run([tmp / 'check', 'problem.cnf', 'witness', '-C'], cwd=tmp,
                                 check=True, capture_output=True)
            assert b's VERIFIED' in res.stdout
            portals.append(dict(file=str(path.relative_to(HERE)), mask=hex(mask), threshold=target,
                                variables=n, clauses=len(cs), cnf_sha256=digest, bytes=len(packed),
                                proof_sha256=sha(packed)))
    checked['c_verified'] = portals
    # For 12 holes at most 208 of the 249 ordinary edges can go on the largest
    # five axes. For 6+6 use the independently checked Q6 high-axis fact.
    bounds = [(80 + 5 * k, 112 - k) for k in range(4)] + [(100, 108), (101, 107), (104, 104)]
    assert max(a + b for a, b in bounds) == 208
    spectra = [list(s) for s in itertools.combinations_with_replacement(range(41, 45), 6) if sum(s) == 249]
    assert len(spectra) == 3 and all(sum(s[-4:]) <= checked['four_axis_cap_with_12_holes'] for s in spectra)
    checked['halves'] = [list(r) for r in bounds]
    checked['sextuples_at_249'] = spectra
    out = HERE / 'inputs.json'
    elapsed = round(cpu() - start, 3)
    if args.record:
        out.write_text(json.dumps(dict(checked=checked, cpu_seconds=elapsed), indent=1) + '\n')
    else:
        assert json.loads(out.read_bytes())['checked'] == checked
    print([checked[f'{k}_holes']['candidate_count'] for k in (4, 5)], len(portals), spectra, elapsed)


if __name__ == '__main__':
    main()
