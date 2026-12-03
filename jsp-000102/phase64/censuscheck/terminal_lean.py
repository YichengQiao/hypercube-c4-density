"""C verification, LRAT conversion and Lean 4.19 full-DIMACS refutations for the 39 fixed boards."""
from gluing import *
import argparse
sys.path.insert(0,str(P))
import terminal as encoder
sys.path.insert(0,str(D.parents[1]/'phase63/shore'))
import run as certificates
def run(lean,record):
    begin=cpu();wc=0;version=sp.check_output([lean,'--version'],text=True).strip();assert 'version 4.19.0' in version
    gs=json.loads((P/'facet302.json').read_bytes())['classes']
    front={(i,h):(int(y,16),int(n,16)) for i,h,y,n in json.loads(gzip.decompress((P/'sharp302-open.json.gz').read_bytes()))}
    base=P/'terminal';records={}
    for p in (base/'run-0-39-12000.json',base/'run-19-2-120000.json'):
        for row in json.loads(p.read_bytes()):
            idx=row[0]
            if idx in records:assert row[:7]==records[idx][:7]
            if idx not in records or row[7]=='UNSAT':records[idx]=row
    assert sorted(records)==list(range(39)) and all(r[7]=='UNSAT' for r in records.values())
    cases=[(r[1],int(r[2],16),r[3]) for r in sorted(records.values())]
    assert sha256(json.dumps(cases,separators=(',',':')).encode()).hexdigest()==json.loads((D/'stabilize302.json').read_bytes())['checked']['sorted_rows_sha256']
    keep={(i,h) for i,h,z in cases}
    tight={(i,h):ts for i,h,ts in encoder.boards(True) if (i,h) in keep}
    slots,_=encoder.readslots();maps={i:encoder.layout(gs[i]) for i,_ in keep}
    out=[];costs={}
    with tempfile.TemporaryDirectory(prefix='q8-facet302-lean-') as td:
        wd=Path(td);ch=certificates.checker(wd)
        for idx in range(39):
            i,h,orbit=cases[idx];row=records[idx]
            n,cls=encoder.formula(i,h,gs[i],front[i,h],tight[i,h],slots,maps[i])
            raw=(f'p cnf {n} {len(cls)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cls)).encode()
            chk=lambda x:sha256(x).hexdigest()
            assert [n,len(cls),chk(raw)]==row[4:7]
            z=(base/f'{idx:03}.drat.gz').read_bytes();proof=gzip.decompress(z)
            (wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(proof)
            certificates.verified(wd);certificates.verified(wd,'-L','trace.lrat')
            lr=(wd/'trace.lrat').read_bytes();inputs=certificates.compact(raw,lr)
            for f,b in inputs.items():(wd/f).write_bytes(b)
            tag=f'Case{idx:02d}';src=wd/(tag+'.lean')
            src.write_text((certificates.UP/'ProofRow.lean').read_text().replace('Shore61.ProofRow','Facet302_64.'+tag))
            v=certificates.compiler(lean,src)
            assert 'Facet302_64.'+tag+'.full_unsat' in v['output'] and 'Lean.ofReduceBool' in v['output'] and 'sorryAx' not in v['output']
            if lean.lower().endswith('.exe'):wc+=v['cpu_s']
            out.append(dict(index=idx,root=i,holes=hex(h),orbit=orbit,vars=n,clauses=len(cls),cnf_sha256=chk(raw),
                drat_gzip_sha256=chk(z),drat_sha256=chk(proof),lrat_sha256=chk(lr),drat_gzip_bytes=len(z),axioms=v['output']))
            costs[idx]={k:v[k] for k in ('cpu_s','peak_KiB','wall_s')}
            if idx%5==0 or idx in (19,38):print('C/LRAT/Lean',idx,flush=True)
    value=dict(rows=out,distinct=39,physical_boards=sum(z for _,_,z in cases),checker_sha256=ch,lean_version=version)
    met=dict(cpu_s=round(cpu()-begin+wc,4),per_lean=costs,peak_KiB=max(certificates.rss(),*(z['peak_KiB'] for z in costs.values())))
    finish('terminal_lean',value,met,record);print(39,met['cpu_s'],met['peak_KiB'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true')
    a=p.parse_args();run(str(Path(a.lean).resolve()),a.record)
