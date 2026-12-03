"""Lean LRAT replay of the final zero-slack root."""
from common import *
import diagram as dg
import re
from extension import dimacs
from zipfile import ZipFile
sys.path.insert(0,str(HERE.parents[1]/'phase63/shore'))
import run as cert

def receipt_identity(data):
    """Keep every checked field; normalize only the official Lean target triple."""
    match = re.fullmatch(
        r"(Lean \(version 4\.19\.0, )[A-Za-z0-9_+.]+(?:-[A-Za-z0-9_+.]+)+"
        r"(, commit 6caaee842e94, Release\))", data["lean"])
    if match is None:
        raise ValueError(f"Expected Lean 4.19.0 release at 6caaee842e94, got {data['lean']!r}")
    return {**data, "lean": match[1] + "<target>" + match[2]}

def run(lean,save):
    t=cost()
    f=HERE/'cert-0-0-1-4-40000-next.json'
    meta,=json.loads(f.read_bytes())['checked']['rows'];j,hs,n,nv,nc,fh,pf=meta;h=int(hs,16)
    assert j==515240 and any((j,h,n,0)==r for r in front())
    keys={(w,m) for _,_,cs in ts(1,h,4) for w,m,p,mp in cs}
    dg.TABLE=dg.tabulate(keys);dg.diagram.cache_clear()
    nn,cs=dg.formula(h,4);b=dimacs(nn,cs);assert (nn,len(cs),hashlib.sha256(b).hexdigest())==(nv,nc,fh)
    with ZipFile(f.with_suffix('.zip')) as g:z=g.read(f'{j}.gz')
    assert [len(z),hashlib.sha256(z).hexdigest()]==pf
    with tempfile.TemporaryDirectory() as td:
        wd=Path(td);ch=cert.checker(wd);(wd/'formula').write_bytes(b);(wd/'proof').write_bytes(gzip.decompress(z))
        cert.verified(wd,'-C');cert.verified(wd,'-L','proof.lrat');lr=(wd/'proof.lrat').read_bytes()
        for k,v in cert.compact(b,lr).items():(wd/k).write_bytes(v)
        f=wd/'Board515240.lean';f.write_bytes((HERE/f.name).read_bytes());o=cert.compiler(lean,f)
        ax=o.pop('output');assert 'Affine67.Board515240.full_unsat' in ax and 'sorryAx' not in ax
    ck=dict(root=1,row=j,mask=hs,variables=nv,clauses=nc,formula_sha256=fh,trace_sha256=hashlib.sha256(lr).hexdigest(),trace_bytes=len(lr),checker=ch,
        lean=sp.check_output([lean,'--version'],text=True).strip(),axioms=ax)
    stats=meter(t)
    if lean.endswith('.exe'):stats['cpu_s']+=o['cpu_s']
    stats['peak_KiB']=max(stats['peak_KiB'],o['peak_KiB']);stats['lean']=o
    fn=HERE/'lean.json'
    identity=receipt_identity(ck)
    if save:fn.write_text(json.dumps(dict(checked=ck,cost=stats),indent=1)+'\n')
    else:assert receipt_identity(json.loads(fn.read_bytes())['checked'])==identity
    print(ck['axioms'],stats,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true');a=p.parse_args();run(str(Path(a.lean).resolve()),a.record)
