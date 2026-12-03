"""The last twenty complete CNFs. Default reconstructs and checks frozen DRAT."""
from final import *
def run(record):
    start=cpu();out=[];path=D/'final40.json.gz'
    if not record:old=read(path)['checked']
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'verify'],capture_output=True,check=True)
        for j,(src,q)in enumerate(read(D/'geometry40.json.gz')['checked']['cases']):
            n,cl=formula(q)
            raw=(f'p cnf {n} {len(cl)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in cl)).encode()
            if record:
                from pysat.solvers import Solver
                with Solver(name='glucose4',bootstrap_with=cl,with_proof=True)as sol:
                    sol.conf_budget(5000);assert sol.solve_limited() is False
                    proof='\n'.join(sol.get_proof())+'\n'
                    conflicts=sol.accum_stats()['conflicts']
            else:conflicts,proof=old[j][-2:]
            (wd/'a').write_bytes(raw);(wd/'b').write_text(proof)
            result=subprocess.run([wd/'verify','a','b','-C'],cwd=wd,capture_output=True,check=True)
            assert b's VERIFIED'in result.stdout
            out.append([src,n,len(cl),sha(raw),conflicts,proof])
    assert len(out)==20
    verify(path,out,cpu()-start,record)
    print('terminal refutations',len(out),'largest conflicts',max(r[-2]for r in out),'cpu',round(cpu()-start,3))
if __name__=='__main__':run('--record' in sys.argv)
