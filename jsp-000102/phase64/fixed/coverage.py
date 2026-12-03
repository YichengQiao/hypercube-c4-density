"""Subtract the eight checked orbits from the actual 3,258-row stage-63 v2 frontier."""
from input64 import *
import argparse
def run(record):
    verified=json.loads((d/"cold.json").read_bytes())["checked"]
    library=rows()
    assert set(map(int,verified))==set(library)
    closed={}
    for n,entry in verified.items():
        i=int(n);gid,seed,weight,_,_=library[i]
        assert entry["global_id"]==gid and entry["quotient"]==seed and entry["label_count_70_spaces"]==70*weight
        if "sat" in entry:
            files=list(d.glob(f"mask-{i}*.drat.gz"))
            files=[p for p in files if p.name.split(".")[0] in (f"mask-{i}",f"mask-{i}-balance")]
            assert len(files)==1 and sha256(files[0].read_bytes()).hexdigest()==entry["sat"]["gzip_sha"]
        assert "sat" in entry or entry["integer_price_gap"]>0
        closed[(6,seed)]=weight
    left=[r for r in data if tuple(r[:2]) not in closed]
    labels=sum(closed.values())*70; old=json.loads((up/"union.json").read_bytes())
    assert len(left)==len(data)-len(closed)
    book=json.loads((up.parent/"rank2/count.json").read_bytes())['checked']['classes']
    total=sum(book[g]['spaces']*weight for g,seed,weight in left)
    assert total==old['remaining_labels']-labels and book[6]['spaces']==70
    raw=json.dumps(left,separators=(',',':')).encode()
    summary=dict(source_sha256=sha256(source).hexdigest(),removed_ids=sorted(library),removed_labels=labels,
        prior_orbits=len(data),prior_period446=len(keep),remaining_period446=sum(g==6 for g,_,_ in left),
        remaining_orbits=len(left),remaining_fixed_heavy_labels=total,raw_sha256=sha256(raw).hexdigest())
    f=d/"coverage.json";z=d/"remaining.json.gz"
    if record:
        f.write_text(json.dumps(summary,indent=1)+"\n");z.write_bytes(gzip.compress(raw,mtime=0))
    else:assert json.loads(f.read_bytes())==summary and gzip.decompress(z.read_bytes())==raw
    print(summary)
if __name__=="__main__":run("--record" in sys.argv)
