"""Replay the physical root-0 endpoint, including all signed clauses, with Lean 4.19."""
import argparse, gzip, hashlib, json, os, resource, subprocess, sys, tempfile, time
from itertools import combinations
from pathlib import Path
HERE=Path(__file__).resolve().parent
AFFINE=HERE.parent/'affine'
sys.path.insert(0,str(AFFINE))
from strongcnf import stronger_formula,stronger_tables
from extension import dimacs,edge
from front import red,roots
sys.path.insert(0,str(HERE.parents[1]/'phase63/shore'))
import run as cert

def sha(b): return hashlib.sha256(b).hexdigest()

def audit_squares(root,h):
    squares=[]
    for i,j in combinations(range(8),2):
        for x in range(256):
            if x&((1<<i)|(1<<j)):continue
            vs=(edge(root,x,i),edge(root,x,j),edge(root,x^(1<<i),j),edge(root,x^(1<<j),i))
            if any(v is False or (type(v) is int and v<0 and (h>>(-v-1))&1) for v in vs):
                continue
            slots=[v-65 for v in vs if type(v) is int and v>0]
            assert slots and len(set(slots))==len(slots)
            squares.append(sum(1<<v for v in slots))
    assert sorted(squares)==sorted(red.primary.square_clauses(roots[root],h))
    return len(squares)

def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true')
    a=p.parse_args();lean=str(Path(a.lean).resolve());t=cert.cpu();wall=time.monotonic()
    root=0;rows=gzip.decompress((AFFINE/'tail0-5.gz').read_bytes()).splitlines()
    assert len(rows)==1
    j,w,n,g=rows[0].split();mask=int(w,16);row=(w.decode(),int(n),int(g),'0x0','0x0')
    assert int(j)==261915 and mask==0x20814020c1242441
    allorig=gzip.decompress((AFFINE/'root0.gz').read_bytes()).splitlines()
    assert allorig[int(j)].split()==[w,n,g]
    sq=audit_squares(root,mask)
    dic,words=stronger_tables(root,[row],24);nv,cs=stronger_formula(root,row,dic,words,24);raw=dimacs(nv,cs)
    ext=json.loads((HERE/'runs.json').read_bytes())['runs'][0];assert ext['level']==24 and sha(raw)==ext['formula_sha256']
    z=(HERE/'root0-cadical195-24.drat.gz').read_bytes();assert sha(z)==ext['proof_sha256'] and len(z)==ext['bytes']
    with tempfile.TemporaryDirectory() as td:
        wd=Path(td);cid=cert.checker(wd)
        (wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(gzip.decompress(z))
        cert.verified(wd,'-C');cert.verified(wd,'-L','proof.lrat');lr=(wd/'proof.lrat').read_bytes()
        objects=cert.compact(raw,lr)
        for k,v in objects.items():(wd/k).write_bytes(v)
        src=HERE/'Root0Board261915.lean';local=wd/src.name;local.write_bytes(src.read_bytes())
        rm=cert.compiler(lean,local);ax=rm.pop('output')
        assert 'Affine66.Root0Board261915.full_unsat' in ax and 'Lean.ofReduceBool' in ax and 'sorryAx' not in ax
    ck=dict(root=root,index=int(j),orbit_weight=int(n),hole_mask=hex(mask),minimum_slack=int(g),strength=24,
        physical_fixed_square_clauses=sq,free_physical_slots=512,formula_variables=nv,formula_clauses=len(cs),formula_bytes=len(raw),
        formula_sha256=sha(raw),certificate_bytes=len(z),certificate_sha256=sha(z),checker_sha256=cid,lrat_bytes=len(lr),lrat_sha256=sha(lr),
        lean_source_sha256=sha(src.read_bytes()),objects={k:[len(v),sha(v)] for k,v in sorted(objects.items())},axioms=ax,
        lean_version=subprocess.check_output([lean,'--version'],text=True).strip())
    metrics=dict(cpu_s=round(cert.cpu()-t+(rm['cpu_s'] if lean.endswith('.exe') else 0),4),wall_s=round(time.monotonic()-wall,4),
        peak_KiB=max(cert.rss(),rm['peak_KiB']),lean=rm)
    out=HERE/'lean.json'
    if a.record:out.write_text(json.dumps(dict(checked=ck,cost=metrics),indent=1)+'\n')
    else:
        saved=json.loads(out.read_bytes())['checked'].copy()
        current=ck['lean_version']
        original=saved.pop('lean_version')
        assert all('version 4.19.0,' in v and 'commit 6caaee842e94' in v for v in (original,current))
        assert {k:v for k,v in ck.items() if k!='lean_version'}==saved
    print(ck['axioms'],ck['formula_sha256'],metrics,flush=True)
if __name__=='__main__':main()
