"""Evaluate the certified three-face charges on every four-face representative (Linux/WSL)."""
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
JSP = HERE.parents[1]
TRANSFER = JSP / "phase11/transfer"
sys.path.insert(0, str(TRANSFER))
from optimized import check
import refine

MASK_HASH = "aa242312febb5be4beeeef02fd53b436e0fa666a0a14a1c2d08b35a6e4a3fed5"


def three_prices(path, weights):
    values = json.loads(path.read_bytes())
    W = lcm(*(w.denominator for w in weights))
    masks, frames, flags, stabilizers, dims = check.direct.lookups()
    terms = check.terms()
    local = check.cop.vectors(terms, values["cop"], dims)
    _, representatives = check.direct.scores(masks, frames, flags, stabilizers, dims,
                                              values, [int(W*w) for w in weights], W)
    marked = {}
    for mask, (root, vertex, *_) in flags.items():
        y = local[5][vertex]
        if root is not None:
            block, row = root
            y += (8 // stabilizers[block]) * local[block][row]
        marked[mask] = W*y
    output = [None] * 4096
    for mask in masks:
        images = [f[0][mask & 15] | f[1][(mask >> 4) & 15] | f[2][mask >> 8] for f in frames]
        output[mask] = representatives[min(images)] + sum(marked[h] for h in images)
    minima, den = check.scores(path, weights)
    assert all(min(output[h] for h in masks if h.bit_count() == e) == y for e,y in minima.items())
    assert max(abs(output[h]) for h in masks).bit_length() + 3 < 127
    return output, den


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    _, B, _, s, I, _, v = refine.inputs()
    V = sum(v)
    table, den = three_prices(TRANSFER/"optimized/witness.json", [a/V for a in v])
    masks = JSP/"baseline/source/research_asymptotic_20261031/baseline/full_masks.bin"
    assert sha256(masks.read_bytes()).hexdigest() == MASK_HASH
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work/"price").write_text("\n".join("x" if v is None else str(v) for v in table))
        subprocess.run(["g++","-std=c++20","-O2",str(HERE/"scan.cpp"),"-o",str(work/"scan")],check=True)
        raw = subprocess.check_output([work/"scan", masks, work/"price"], text=True)
    minimum, argmin = {}, {}
    for row in raw.splitlines():
        e, score, mask = map(int,row.split())
        minimum[e], argmin[e] = score, mask
    assert set(minimum) == set(range(25))
    t = F(json.loads((JSP/"phase11/frontier8/round-five.json").read_bytes())["slope"])
    X, Y = B+t*F(I,32*refine.S), refine.D-t*s
    unit = Y*8*den/(refine.D*V)
    upper,(i,j,A,L) = check.grouped.calibrate(minimum,unit,X/Y,32)
    assert all(m >= A+L*e for e,m in minimum.items())
    assert upper == (X-refine.D*V*A/(8*den))/(Y+32*refine.D*V*L/(8*den))
    previous = F(json.loads((TRANSFER/"final.json").read_bytes())["upper"])
    assert upper <= previous
    result = dict(upper=str(upper),decimal=refine.dec(upper),improvement=refine.dec(previous-upper),
                  support=[i,j],intercept=str(A),slope=str(L),denominator=str(8*den),
                  minimum={str(k):str(v) for k,v in minimum.items()},argmin=argmin,
                  orbits=3212821,mask_sha256=MASK_HASH,elapsed_seconds=time.perf_counter()-start)
    if args.out: args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ("minimum","argmin")}))


if __name__ == "__main__":
    main()
