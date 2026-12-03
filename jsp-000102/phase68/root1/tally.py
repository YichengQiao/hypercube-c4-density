"""Verify disjoint coverage and compute the complete next labelled-mask ledger."""
import argparse,collections,gzip,hashlib,json
from run import HERE,physical_rows
def main(record):
    rows=physical_rows();byid={j:(h,n,g) for j,h,n,g in rows};assert len(byid)==len(rows)
    live={j for j,(h,n,g) in byid.items() if g==1};found=set()
    for name in ['pass1','pass2','pass3']:
        ck=json.loads((HERE/(name+'.json')).read_bytes())['checked']
        dead=set(ck['closed']);rem=set(ck['open'])
        assert len(dead)==len(ck['closed']) and len(rem)==len(ck['open'])
        assert not (dead&rem) and dead|rem==live and not found&dead
        assert ck['closed_labels']==sum(byid[j][1] for j in dead)
        live=rem;found.update(dead)
    assert not live and len(found)==291 and sum(byid[j][1] for j in found)==578
    remaining=[r for r in rows if r[0] not in found]
    out=''.join(f'1 {j} {h:016x} {n} {g}\n' for j,h,n,g in remaining).encode()
    residual=HERE/'remaining.txt.gz';tally=HERE/'summary.json'
    groups=[[g,sum(1 for row in remaining if row[-1]==g),sum(r[2] for r in remaining if r[-1]==g)] for g in (2,3,4)]
    data=dict(initial_orbits=len(rows),initial_labels=sum(r[2] for r in rows),
              closed_orbits=len(found),closed_labels=578,remaining_orbits=len(remaining),
              remaining_labels=sum(r[2] for r in remaining),by_slack=groups,
              raw_sha256=hashlib.sha256(out).hexdigest())
    if record:
        residual.write_bytes(gzip.compress(out,mtime=0));tally.write_text(json.dumps(data,indent=1)+'\n')
    else:
        assert gzip.decompress(residual.read_bytes())==out and json.loads(tally.read_bytes())==data
    print(data)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)
