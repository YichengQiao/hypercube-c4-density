"""Apply the independently checked chart-zero endpoint to the frozen mask ledger."""
from pathlib import Path
import argparse,gzip,hashlib,json
D=Path(__file__).resolve().parent
def main(write):
    digest=lambda x:hashlib.sha256(x).hexdigest()
    old=gzip.decompress((D.parent/'affine/remaining.txt.gz').read_bytes())
    assert digest(old)=='87cca546a9570a05fe33642a65f37de43e28b728d5d197df45b9a4b93aa17e72'
    proof=json.loads((D/'runs.json').read_bytes())['runs'][0]
    assert proof['status']=='UNSAT independently checked'
    blob=(D/'root0-cadical195-24.drat.gz').read_bytes()
    assert digest(blob)==proof['proof_sha256']
    rows=old.splitlines(keepends=True);remove=[s for s in rows if s.split()[0]==b'0']
    assert remove==[f"0 {proof['index']} {int(proof['mask'],16):016x} 2 3\n".encode()]
    final=b''.join(s for s in rows if s not in remove)
    entries=[x.split() for x in final.splitlines()]
    assert all(x[0]==b'1' for x in entries)
    labels=sum(int(x[3]) for x in entries)
    assert (len(entries),labels)==(2007,3988)
    out=dict(completely_closed_roots=[0,*range(2,20)],open_root=1,remaining_orbits=len(entries),
             remaining_labelled=labels,raw_sha256=digest(final),source_orbits=len(rows))
    f=D/'remaining.txt.gz';t=D/'front.json'
    if write:
        f.write_bytes(gzip.compress(final,mtime=0));t.write_text(json.dumps(out,indent=1)+'\n')
    else:
        assert final==gzip.decompress(f.read_bytes()) and json.loads(t.read_bytes())==out
    print(out)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--record',action='store_true');main(p.parse_args().record)
