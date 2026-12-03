"""Each row uses its own fixed physical graph formula. Verify every archived proof in C."""
from common import *
import diagram as dg
from pysat.solvers import Solver
from extension import dimacs,elist,audit_edges
from zipfile import ZipFile,ZIP_STORED,ZipInfo
from contextlib import ExitStack
sha=lambda b:hashlib.sha256(b).hexdigest()
def batch(gap,lo,hi,tol,budget,save,prior=None):
    start=cost();rows=[r for r in front() if r[-1]==gap]
    if prior:
        before=set(json.loads((HERE/(prior+'.json')).read_bytes())['checked']['unresolved'])
        rows=[r for r in rows if r[0] in before]
    rows=rows[lo:hi]
    name=f'cert-{gap}-{lo}-{hi}-{tol}-{budget}'+('-next' if prior else '')
    keys={(w,m) for j,h,n,g in rows for _,_,cs in ts(1,h,tol) for w,m,p,mp in cs}
    dg.TABLE=dg.tabulate(keys);dg.diagram.cache_clear();meta=[];openrows=[];conflicts=[]
    with tempfile.TemporaryDirectory() as tmp,ZipFile(HERE/(name+'.zip'),'w' if save else 'r',compression=ZIP_STORED) as archive:
        wd=Path(tmp);check=wd/'check';sp.run(['gcc','-O2',HERE.parents[2]/'proof/q6_recheck/drat-trim.c','-o',check],check=True,capture_output=True)
        def check_proof(*opts):
            p=sp.run([check,'formula','proof',*opts],cwd=wd,capture_output=True)
            assert p.returncode==0 and b's VERIFIED' in p.stdout,p.stdout[-600:]
        for j,h,n,g in rows:
            nv,cs=dg.formula(h,tol);raw=dimacs(nv,cs);(wd/'formula').write_bytes(raw);fn=f'{j}.gz'
            if save:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as s:
                    s.conf_budget(budget);ans=s.solve_limited();conf=s.accum_stats()['conflicts']
                    conflicts.append([j,conf,ans])
                    if ans:
                        model={v+64 for v in s.get_model() if 1<=v<=512}|{v+1 for v in range(64) if h>>v&1}
                        es=elist(1,model);axes,fc=audit_edges(es);assert len(es)==683 and fc[4]==0
                        (HERE/'683.json').write_text(json.dumps(es));raise RuntimeError('683 physical witness found')
                    if ans is False:
                        (wd/'proof').write_text('\n'.join(s.get_proof())+'\n');dst=wd/'trim'
                        if dst.exists():dst.unlink()
                        check_proof('-C','-l','trim')
                        proof=gzip.compress(dst.read_bytes() if dst.exists() else b'0\n',mtime=0)
                        archive.writestr(ZipInfo(fn,(2026,12,3,0,0,0)),proof)
            if fn in archive.namelist():
                proof=archive.read(fn);(wd/'proof').write_bytes(gzip.decompress(proof));check_proof('-C')
                flag=[len(proof),sha(proof)]
            else:
                flag=None;openrows.append(j)
            meta.append([j,f'{h:016x}',n,nv,len(cs),sha(raw),flag])
            if save and len(meta)%10==0:print(len(meta),'open',len(openrows),'cpu',round(cost()-start,3),flush=True)
    data=dict(gap=gap,lo=lo,hi=hi,tol=tol,requested_conflicts=budget,prior=prior,rows=meta,unresolved=openrows,
              certified=len(meta)-len(openrows),proof_bytes=sum(r[-1][0] for r in meta if r[-1]))
    commit(name,data,start,save)
    if save:(HERE/(name+'-solver.json')).write_text(json.dumps(conflicts,separators=(',',':'))+'\n')
    print(name,'closed',data['certified'],'open',len(openrows),'size',data['proof_bytes'],meter(start),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('gap',type=int);p.add_argument('lo',type=int);p.add_argument('hi',type=int);p.add_argument('tol',type=int);p.add_argument('budget',type=int);p.add_argument('--prior');p.add_argument('--record',action='store_true')
    a=p.parse_args();batch(a.gap,a.lo,a.hi,a.tol,a.budget,a.record,a.prior)
