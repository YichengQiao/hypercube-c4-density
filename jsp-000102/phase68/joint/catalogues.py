"""Read the physical Q5 and Q6 edge words, reconstruct endpoints and check their squares."""
import argparse
import gzip
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path
from time import process_time

HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]


def physical_check(n, rows, size):
    vertices = range(1 << n)
    scatter = []
    for axis in range(n):
        lower = [x for x in vertices if not x & (1 << axis)]
        blocks = [lower[j:j + 8] for j in range(0, len(lower), 8)]
        scatter.append([[sum(1 << x for k, x in enumerate(block) if byte >> k & 1)
                         for byte in range(256)] for block in blocks])
    spectra = Counter()
    for packed, multiplicity in rows:
        assert len(packed) == n and all(0 <= w < (1 << (1 << (n - 1))) for w in packed)
        directional = tuple(w.bit_count() for w in packed)
        assert sum(directional) == size
        starts = [sum(lookup[(word >> (8 * j)) & 255] for j, lookup in enumerate(axis))
                  for axis, word in zip(scatter, packed)]
        for i, j in itertools.combinations(range(n), 2):
            # All four edges of a square would appear at the same lower vertex.
            assert starts[i] & (starts[i] >> (1 << j)) & starts[j] & (starts[j] >> (1 << i)) == 0
        spectra[tuple(sorted(directional))] += 1
        assert multiplicity > 0
    return dict(orbits=len(rows), labelled=sum(m for words, m in rows),
                direction_values=sorted({k for spec in spectra for k in spec}),
                spectra=[[list(spec), count] for spec, count in sorted(spectra.items())])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    start = process_time()
    inputs = [JSP / 'phase19/catalogue/five.json'] + [
        JSP / f'phase64/census/atlas{n}.json.gz' for n in (131, 132)]
    result = {'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}}
    five = json.loads(inputs[0].read_bytes())['checked']['classes']
    rows = [([(w >> (16 * i)) & 65535 for i in range(5)], size)
            for e, w, size in five if e == 56]
    result['56'] = physical_check(5, rows, 56)
    assert (result['56']['orbits'], result['56']['labelled'], result['56']['direction_values']) == (11, 10160, [8, 10, 12])
    for n, src, count, labelled in zip((131, 132), inputs[1:], (12114, 122), (543928320, 3375360)):
        raw = json.loads(gzip.decompress(src.read_bytes()))['graphs']
        result[str(n)] = item = physical_check(6, [(w[:6], w[6]) for w in raw], n)
        assert item['orbits'] == count and item['labelled'] == labelled and max(item['direction_values']) <= 25
    dest = HERE / 'catalogues.json'
    cpu = round(process_time() - start, 3)
    if args.record:
        dest.write_text(json.dumps(dict(checked=result, cpu_seconds=cpu), indent=1) + '\n')
    else:
        assert json.loads(dest.read_bytes())['checked'] == result
    print([(k, result[k]['orbits'], result[k]['direction_values']) for k in ('56', '131', '132')], cpu)


if __name__ == '__main__':
    main()
