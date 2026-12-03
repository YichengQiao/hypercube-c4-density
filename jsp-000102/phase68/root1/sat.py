"""Independent physical CNFs using only the older optimal-word implications."""
import argparse,gzip,hashlib,json,subprocess,tempfile
from pathlib import Path
from run import HERE,J,cost,meter,physical_rows
from common import ts
import diagram as dg
from extension import dimacs,elist,audit_edges
from pysat.solvers import Solver

def main(record):
    t=cost();ids=[55908,67408,67974];requested=18000
    byid={r[0]:r for r in physical_rows()}
    keys={(w,m) for j in ids for _,_,areas in ts(1,byid[j][1],3) for w,m,p,mp in areas}
    dg.TABLE=dg.tabulate(keys);dg.diagram.cache_clear()
    rows=[];discovery=[]
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);checker=wd/'check'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        def verify(*args):
            q=subprocess.run([checker,'formula','proof','-C',*args],capture_output=True,cwd=wd)
            assert q.returncode==0 and b's VERIFIED' in q.stdout
        for j in ids:
            _,h,n,g=byid[j];nv,cs=dg.formula(h,3);raw=dimacs(nv,cs)
            (wd/'formula').write_bytes(raw);dest=HERE/f'{j}.drat.gz'
            if record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as sol:
                    sol.conf_budget(requested);ans=sol.solve_limited();conf=sol.accum_stats()['conflicts']
                    if ans:
                        chosen={v+64 for v in sol.get_model() if 1<=v<=512}|{v+1 for v in range(64) if h>>v&1}
                        ed=elist(1,chosen);dirs,faces=audit_edges(ed);assert len(ed)==683 and faces[4]==0
                        (HERE/'683.json').write_text(json.dumps(ed));raise RuntimeError('683 witness')
                    if ans is False:
                        (wd/'proof').write_text('\n'.join(sol.get_proof())+'\n')
                        trim=wd/'trim';trim.unlink(missing_ok=True);verify('-l','trim')
                        dest.write_bytes(gzip.compress(trim.read_bytes() if trim.exists() else b'0\n',mtime=0))
                    discovery.append([j,ans,conf])
            info=None
            if dest.exists():
                z=dest.read_bytes();(wd/'proof').write_bytes(gzip.decompress(z));verify()
                info=[len(z),hashlib.sha256(z).hexdigest()]
            rows.append([j,format(h,'016x'),n,nv,len(cs),hashlib.sha256(raw).hexdigest(),info])
    path=HERE/'sat.json';checked=dict(boards=rows,requested=requested,tolerance=3)
    if record:path.write_text(json.dumps(dict(checked=checked,discovery=discovery,cost=meter(t)),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==checked
    print('C-verified independent SAT boards',sum(x[-1] is not None for x in rows),'of',len(ids),meter(t))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)
