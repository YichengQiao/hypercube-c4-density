from front import *
from pysat.solvers import Glucose4
from extension import dimacs,audit_edges,elist

from strongcnf import stronger_formula,stronger_tables

def run(ids,save,tol=0):
    start=cost();checked=[]
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);exe=wd/'check'
        sp.run(['gcc','-O2',D.parents[2]/'proof/q6_recheck/drat-trim.c','-o',exe],check=True,capture_output=True)
        for root,stage in ids:
            rows=[r.split() for r in gzip.decompress((D/f'tail{root}-{stage}.gz').read_bytes()).splitlines()]
            records=[(h.decode(),int(n),int(g),'0x0','0x0') for j,h,n,g in rows]
            if not records:continue
            dd,words=stronger_tables(root,records,tol) if tol else board.opts(root,records)
            for (jb,hb,*_),row in zip(rows,records):
                j=int(jb);nv,cs=stronger_formula(root,row,dd,words,tol) if tol else board.formulate(root,row,dd,words);raw=dimacs(nv,cs);(wd/'f').write_bytes(raw)
                path=D/(f'proof{root}-{j}'+(f'-s{tol}' if tol else '')+'.drat.gz');conf=0
                if save:
                    with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
                        sol.conf_budget(22000 if tol==25 else 10000 if tol else 3500);result=sol.solve_limited();conf=sol.accum_stats()['conflicts']
                        if result:
                            h=int(hb,16);truth={v+64 for v in sol.get_model() if 1<=v<=512}|{k+1 for k in range(64) if h>>k&1}
                            es=elist(root,truth);axes,fc=audit_edges(es);assert len(es)==683 and fc[4]==0
                            (D/'683.json').write_text(json.dumps(es));raise RuntimeError('found graph')
                        if result is None:
                            print('unresolved',root,j,conf,flush=True);continue
                        (wd/'proof').write_text('\n'.join(sol.get_proof())+'\n')
                    compact=wd/'compact'
                    if compact.exists():compact.unlink()
                    run=sp.run([exe,'f','proof','-C','-l','compact'],cwd=wd,capture_output=True)
                    assert run.returncode==0 and b's VERIFIED' in run.stdout
                    path.write_bytes(gzip.compress(compact.read_bytes() if compact.exists() else b'0\n',mtime=0))
                if not path.exists():continue
                z=path.read_bytes();(wd/'proof').write_bytes(gzip.decompress(z))
                run=sp.run([exe,'f','proof','-C'],cwd=wd,capture_output=True);assert run.returncode==0 and b's VERIFIED' in run.stdout
                checked.append([root,j,row[0],nv,len(cs),hashlib.sha256(raw).hexdigest(),len(z),hashlib.sha256(z).hexdigest()])
                print(root,j,conf,len(z),flush=True)
    commit('sat'+'-'.join(f'{i}_{s}' for i,s in ids)+(f'-s{tol}' if tol else ''),checked,meter(start),save);print('cost',meter(start),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('pairs',nargs='+');p.add_argument('--record',action='store_true');p.add_argument('--strength',type=int,default=0);a=p.parse_args();run([tuple(map(int,p.split(','))) for p in a.pairs],a.record,a.strength)
