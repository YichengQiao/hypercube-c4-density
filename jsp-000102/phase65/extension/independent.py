"""Second endpoint route using C-checked DRAT on the 76 physical formulas."""
from board import *
from zipfile import ZipFile,ZipInfo,ZIP_STORED
def do(roots_to_do,save):
    start=cost();report=[];totals=[]
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);checker=wd/'check'
        sp.run(['gcc','-O2',D.parents[2]/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        path=D/'independent-proofs.zip'
        with ZipFile(path,'w' if save else 'r') as arch:
            for root in roots_to_do:
                st=cost();allrows=data(root);last=json.loads((D/f'slack{root}.json').read_bytes())['checked']['remaining']
                ids=[row[0] for row in last]
                dd,words=opts(root,[allrows[j] for j in ids]);hard=0
                for j in ids:
                    row=allrows[j];n,cs=formulate(root,row,dd,words)
                    raw=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode()
                    (wd/'f').write_bytes(raw);dest=f'r{root}-{j:03}.drat.gz'
                    if save:
                        with Glucose4(bootstrap_with=cs,with_proof=True) as solver:
                            solver.conf_budget(5000);ans=solver.solve_limited();conf=solver.accum_stats()['conflicts']
                            if ans is None:hard+=1;continue
                            if ans:raise RuntimeError('terminal differs from the native physical proof')
                            (wd/'p').write_text('\n'.join(solver.get_proof())+'\n')
                        trim=wd/'compact'
                        if trim.exists():trim.unlink()
                        run=sp.run([checker,'f','p','-C','-l','compact'],cwd=wd,capture_output=True)
                        assert run.returncode==0 and b's VERIFIED' in run.stdout
                        z=gzip.compress(trim.read_bytes() if trim.exists() else b'0\n',mtime=0)
                        arch.writestr(ZipInfo(dest,(2026,12,3,0,0,0)),z,compress_type=ZIP_STORED)
                    else:
                        if dest not in arch.namelist():hard+=1;continue
                        z=arch.read(dest)
                    (wd/'p').write_bytes(gzip.decompress(z))
                    run=sp.run([checker,'f','p','-C'],cwd=wd,capture_output=True)
                    assert run.returncode==0 and b's VERIFIED' in run.stdout
                    report.append([root,j,row[0],n,len(cs),sha256(raw).hexdigest(),len(z),sha256(z).hexdigest()])
                totals.append([root,len(ids),hard]);print(root,'unproved by this route',hard,'cpu',round(cost()-st,2),flush=True)
    checked=dict(rows=report,by_root=totals,compressed_bytes=sum(z[6] for z in report),archive=sha256(path.read_bytes()).hexdigest())
    costs=dict(cpu_s=round(cost()-start,4),peak_KiB=max(resource.getrusage(j).ru_maxrss for j in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    out=D/'independent.json'
    if save:out.write_text(json.dumps(dict(checked=checked,cost=costs),separators=(',',':'))+'\n')
    else:assert json.loads(out.read_bytes())['checked']==checked
    print('total',len(report),costs,flush=True)
if __name__=='__main__':do(range(12,20),'--record' in sys.argv)
