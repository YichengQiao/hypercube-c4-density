"""Regenerate the four complete signed CNFs and check them by Lean 4.19's LRAT checker."""
from front import *
from extension import dimacs
from strongcnf import stronger_formula,stronger_tables
sys.path.insert(0,str(D.parents[1]/'phase63/shore'))
import run as cert

def run(lean,record):
    start=cost();seen=[];ms=[];extra=0
    proofs=json.loads((D/'sat4_3-6_2-8_2.json').read_bytes())['checked']
    proofs+=json.loads((D/'sat0_5-9_5-s24.json').read_bytes())['checked']
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);src_hash=cert.checker(wd)
        for i in (6,8,9):
            rs=[r for r in proofs if r[0]==i]
            local=[(hs,0,0,'0x0','0x0') for root,j,hs,*_ in rs]
            dic,words=stronger_tables(i,local,24) if i==9 else board.opts(i,local)
            for rec,r in zip(rs,local):
                root,j,hs,nv,nc,fh,nz,ph=rec
                raw=dimacs(*(stronger_formula(i,r,dic,words,24) if i==9 else board.formulate(i,r,dic,words)));assert hashlib.sha256(raw).hexdigest()==fh
                z=(D/(f'proof{root}-{j}'+('-s24' if i==9 else '')+'.drat.gz')).read_bytes();assert len(z)==nz and hashlib.sha256(z).hexdigest()==ph
                (wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(gzip.decompress(z))
                cert.verified(wd,'-C');cert.verified(wd,'-L','trace.lrat')
                lr=(wd/'trace.lrat').read_bytes()
                for k,v in cert.compact(raw,lr).items():(wd/k).write_bytes(v)
                name=f'Root{root}Board{j}'
                f=wd/(name+'.lean');f.write_text((cert.UP/'ProofRow.lean').read_text().replace('Shore61.ProofRow','Affine66.'+name))
                z=cert.compiler(lean,f);o=z.pop('output');assert name+'.full_unsat' in o and 'sorryAx' not in o
                if lean.endswith('.exe'):extra+=z['cpu_s']
                seen.append([i,j,fh,hashlib.sha256(lr).hexdigest(),o]);ms.append(z)
        f=wd/'Debt66.lean';f.write_bytes((D/'Debt66.lean').read_bytes())
        z=cert.compiler(lean,f);debt=z.pop('output');assert 'sorryAx' not in debt and 'Lean.ofReduceBool' not in debt
        if lean.endswith('.exe'):extra+=z['cpu_s']
        ms.append(z)
    mt=meter(start);mt['cpu_s']+=extra;mt['modules']=ms;mt['peak_KiB']=max(mt['peak_KiB'],max(z['peak_KiB'] for z in ms))
    ck=dict(checker=src_hash,lrats=seen,native_debt=debt,lean=sp.check_output([lean,'--version'],text=True).strip())
    if record:
        commit('lean',ck,mt,True)
    else:
        saved=json.loads((D/'lean.json').read_bytes())['checked'].copy()
        original=saved.pop('lean')
        current=ck.pop('lean')
        assert all('version 4.19.0,' in v and 'commit 6caaee842e94' in v for v in (original,current))
        assert json.loads(json.dumps(ck))==saved
    print('Lean complete',mt,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--record',action='store_true');a=p.parse_args();run(str(Path(a.lean).resolve()),a.record)
