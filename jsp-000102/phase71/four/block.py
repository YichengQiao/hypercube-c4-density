"""Complete refutations after projecting away unneeded low-room and joining edges."""
from barm import *
def run(start,count,record):
    clock=cpu();refs=cases(40)
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'verify'],capture_output=True,check=True)
        for s in range(start,start+count):
            targets=read(D/f'B{s:02}.json.gz')['checked'];file=D/f'proof{s:02}.json.gz'
            if not record:old=read(file)['checked']
            done=[];t=cpu()
            for k,((i,ms),(j,r,h,q)) in enumerate(zip(targets,refs[100*s:100*s+100],strict=True)):
                assert i==j
                n,c=model(h,q)
                for w in ms:
                    a=int(w,16);assert 0<=a<2**160
                    c.append(blockB(a))
                raw=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
                if record:
                    from pysat.solvers import Solver
                    with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as sol:
                        sol.conf_budget(200000);assert sol.solve_limited() is False
                        proof='\n'.join(sol.get_proof())+'\n'
                else:proof=old[k][2]
                (wd/'a').write_bytes(raw);(wd/'b').write_text(proof)
                cresult=subprocess.run([wd/'verify','a','b','-C'],cwd=wd,capture_output=True,check=True)
                assert b's VERIFIED'in cresult.stdout
                done.append([i,sha(raw),proof])
            if record:file.write_bytes(gzip.compress(encode(dict(checked=done,cpu_s=round(cpu()-t,3))),compresslevel=4,mtime=0))
            else:assert old==done
            print(s,len(done),file.stat().st_size,round(cpu()-clock,3),flush=True)
            if record and cpu()-clock>146 and s+1<start+count:raise RuntimeError('pause at next shard')
if __name__=='__main__':run(*map(int,sys.argv[1:3]),'--record'in sys.argv)

