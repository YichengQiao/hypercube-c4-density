"""Verify all 88 packings on actual cube edges using the public one-square graph."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "layers/one-square.edges"
SEED = "00ba0454a85c3db7ecf4a76d76468ac9d2e4eb73c4fac189740272ff8cd4b6b4"


def physical_faces():
    squares = {}
    for x in range(128):
        for j,i in combinations(range(7),2):
            if x & ((1<<i) | (1<<j)):
                continue
            a,b = x + (1<<i), x + (1<<j)
            squares[x,i,j] = frozenset(((x,a),(x,b),(a,a+b-x),(b,a+b-x)))
    assert len(squares) == 672
    return squares


def read_seed():
    raw = BASE.read_bytes()
    assert sha256(raw).hexdigest() == SEED
    edges = [tuple(map(int,s.split())) for s in raw.splitlines()]
    assert len(edges) == len(set(edges)) == 683
    assert all(0 <= a < b < 256 and (a^b).bit_count()==1 for a,b in edges)
    shore = {a for a,b in edges if a^b == 128}
    old = shore-{39}
    facets = [{(x%128,y%128) for x,y in edges if x//128 == y//128 == s} for s in (0,1)]
    assert len(shore)==85 and len(old)==84 and [len(e) for e in facets]==[299,299]
    assert not {e for e in facets[0]&facets[1] if set(e)<=old}
    assert {e for e in facets[0]&facets[1] if set(e)<=shore}=={(37,39)}
    return old,facets


def read_tables(create):
    dest=HERE/"charts.json"
    if create:
        root=HERE.parent/"fixed-shore/finished.json"
        arr=json.loads(root.read_bytes())["cases"]
        ds=[[r["side"],r["added"],r["packed"]] for r in arr]
        dest.write_text(json.dumps(ds,separators=(",",":"))+"\n")
    return json.loads(dest.read_bytes())


def verify(tables):
    old,facets=read_seed()
    squares=physical_faces()
    all_edges=set.union(*(set(q) for q in squares.values()))
    assert len(all_edges)==448 and all(not any(q<=f for q in squares.values()) for f in facets)
    expected={(s,x) for s in (0,1) for x in set(range(128))-old}
    seen, rows = set(), []
    for s,z,w in tables:
        assert (s,z) in expected-seen
        seen.add((s,z))
        shore=old|{z}
        banned={e for e in facets[s] if set(e)<=shore}
        packs=[squares[tuple(q)] for q in w]
        used=set().union(*packs)
        assert len(used)==4*len(packs) and used.isdisjoint(banned)
        available=len(all_edges)-len(banned)
        upper=available-len(packs)
        assert 299+85+upper <= 682
        rows.append([s,z,len(banned),len(packs),upper])
    assert seen==expected and len(rows)==88
    return {"cases":rows,"seed_sha256":SEED,
            "directions_upper_counts":dict(sorted(Counter(r[-1] for r in rows).items())),
            "charts_sha256":sha256((HERE/"charts.json").read_bytes()).hexdigest()}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--from-fixed-shore",action="store_true",help="Regenerate the packings from finished.json.")
    p.add_argument("--record",action="store_true",help=argparse.SUPPRESS)
    opt=p.parse_args()
    result=json.loads(json.dumps(verify(read_tables(opt.from_fixed_shore))))
    dest=HERE/"verified.json"
    if opt.record:
        dest.write_text(json.dumps(result,separators=(",",":"))+"\n")
    else:
        assert json.loads(dest.read_bytes())==result
    print("88 verified",result["directions_upper_counts"],result["charts_sha256"])


if __name__=="__main__":
    main()
