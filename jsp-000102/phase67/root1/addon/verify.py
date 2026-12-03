"""Rebuild any individually certified zero-slack formula and check its Lean 4.19 LRAT statement."""
from pathlib import Path
import argparse, gzip, hashlib, json, subprocess, sys, tempfile
from zipfile import ZipFile

ADDON=Path(__file__).resolve().parent
ROOT1=ADDON.parent
sys.path.insert(0,str(ROOT1))
from lean import receipt_identity
import common
import diagram
from extension import dimacs
sys.path.insert(0,str(ROOT1.parents[1]/'phase63/shore'))
import run as lrat

def sha(data):
    return hashlib.sha256(data).hexdigest()

def theorem_source(j):
    old=(ROOT1/'Board515240.lean').read_text()
    return old.replace('Affine67.Board515240',f'Affine67.Board{j}').encode()

def indexed():
    summary=json.loads((ROOT1/'summary.json').read_bytes())['checked']
    inputs={j:(f'{h:016x}',n) for j,h,n,g in common.front() if g==0}
    records={}
    for name,attempted,closed,archive_hash,proof_bytes in summary['parts']:
        path=ROOT1/(name+'.json')
        data=json.loads(path.read_bytes())['checked']
        assert len(data['rows'])==attempted and data['certified']==closed
        arc=ROOT1/(name+'.zip')
        assert sha(arc.read_bytes())==archive_hash
        count=0
        with ZipFile(arc) as z:
            for j,h,n,nv,nc,fh,pf in data['rows']:
                if pf is None:continue
                assert j not in records and inputs[j]==(h,n)
                b=z.read(f'{j}.gz')
                assert len(b)==pf[0] and sha(b)==pf[1]
                records[j]=dict(row=j,mask=h,weight=n,tolerance=data['tol'],archive=arc.name,
                    variables=nv,clauses=nc,formula_sha256=fh,proof_sha256=pf[1],lean_source_sha256=sha(theorem_source(j)))
                count+=1
            assert len(z.namelist())==count==closed
    assert set(records)==set(inputs) and len(records)==141
    return records

def run_row(j,rec,lean):
    clock=common.cost()
    h=int(rec['mask'],16);tol=rec['tolerance']
    cells={(w,m) for _,_,cs in common.ts(1,h,tol) for w,m,p,mp in cs}
    diagram.TABLE=diagram.tabulate(cells);diagram.diagram.cache_clear()
    nv,clauses=diagram.formula(h,tol);full=dimacs(nv,clauses)
    assert (nv,len(clauses),sha(full))==(rec['variables'],rec['clauses'],rec['formula_sha256'])
    with ZipFile(ROOT1/rec['archive']) as arc:proof=arc.read(f'{j}.gz')
    assert sha(proof)==rec['proof_sha256']
    with tempfile.TemporaryDirectory() as t:
        wd=Path(t);checker=lrat.checker(wd);(wd/'formula').write_bytes(full);(wd/'proof').write_bytes(gzip.decompress(proof))
        lrat.verified(wd,'-C');lrat.verified(wd,'-L','proof.lrat')
        trace=(wd/'proof.lrat').read_bytes()
        for key,b in lrat.compact(full,trace).items():(wd/key).write_bytes(b)
        src=theorem_source(j);assert sha(src)==rec['lean_source_sha256']
        filename=wd/f'Board{j}.lean';filename.write_bytes(src)
        cpu=lrat.compiler(lean,filename);output=cpu.pop('output')
    assert f'Affine67.Board{j}.full_unsat' in output and 'Lean.ofReduceBool' in output and 'sorryAx' not in output
    deterministic=dict(row=j,mask=rec['mask'],formula_sha256=sha(full),trace_sha256=sha(trace),trace_bytes=len(trace),
        checker=checker,axioms=output,lean=subprocess.check_output([lean,'--version'],text=True).strip())
    metrics=common.meter(clock);metrics['cpu_s']+=cpu['cpu_s'] if lean.endswith('.exe') else 0
    metrics['peak_KiB']=max(cpu['peak_KiB'],metrics['peak_KiB']);metrics['lean']=cpu
    return deterministic,metrics

def main():
    p=argparse.ArgumentParser(description=__doc__);g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--list',action='store_true');g.add_argument('--row',type=int);g.add_argument('--all',action='store_true')
    p.add_argument('--lean');p.add_argument('--record',action='store_true',help='write a named receipt inside this addendum')
    a=p.parse_args();records=indexed();lock=ADDON/'index.json'
    ordered=[records[j] for j in sorted(records)]
    if a.list and a.record:lock.write_text(json.dumps(ordered,separators=(',',':'))+'\n')
    else:assert json.loads(lock.read_bytes())==ordered
    if a.list:
        print(' '.join(str(r['row']) for r in ordered));return
    if not a.lean:p.error('--lean /absolute/path/to/lean is required')
    todo=sorted(records) if a.all else [a.row]
    for j in todo:
        if j not in records:p.error(f'row {j} is outside this certificate ledger')
        ck,mt=run_row(j,records[j],str(Path(a.lean).resolve()))
        identity=receipt_identity(ck)
        fn=ADDON/f'row{j}.json'
        if a.record:fn.write_text(json.dumps(dict(checked=ck,cost=mt),indent=1)+'\n')
        elif fn.exists():assert identity==receipt_identity(json.loads(fn.read_bytes())['checked'])
        if j==515240:
            old=receipt_identity(json.loads((ROOT1/'lean.json').read_bytes())['checked'])
            assert all(identity[k]==old[k] for k in identity)
        print(f'Affine67.Board{j}.full_unsat',ck['formula_sha256'],mt,flush=True)
if __name__=='__main__':main()
