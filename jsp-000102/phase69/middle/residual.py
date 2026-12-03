"""Second solver on exactly the two named unresolved canonical boards."""
import argparse,gzip,json,subprocess,tempfile
from pathlib import Path
from terminal import D,J,cpu,sha,encode,check_witness

def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');args=a.parse_args()
    dest=D/'residual.json.gz'
    old={} if args.record else json.loads(gzip.decompress(dest.read_bytes()))['checked']
    if args.record:from pysat.solvers import Solver
    start=cpu();records=[]
    with tempfile.TemporaryDirectory() as td:
        w=Path(td);subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'check'],check=True,capture_output=True)
        for case in ('40-2','41-0'):
            src=D/f'term-{case}-q-first.json.gz';res=json.loads(gzip.decompress(src.read_bytes()))['checked']
            r,=[r for r in res['cases'] if r['answer'] is None];h=int(r['holes'],16);ds=res['degrees']
            nv,cs=encode(h,ds);raw=(f'p cnf {nv} {len(cs)}\n'+''.join(' '.join(map(str,rr))+' 0\n' for rr in cs)).encode()
            assert sha(raw)==r['cnf_sha']
            if args.record:
                with Solver(name='glucose4',bootstrap_with=cs,with_proof=True) as sol:
                    sol.conf_budget(25000);v=sol.solve_limited()
                    ev=(('\n'.join(sol.get_proof())+'\n').encode().hex() if v is False else
                        check_witness(set(sol.get_model()),h,ds) if v is True else None)
            else:v,ev=old[len(records)]['status'],old[len(records)]['evidence']
            if v is False:
                (w/'a').write_bytes(raw);(w/'p').write_bytes(bytes.fromhex(ev))
                q=subprocess.run([w/'check','a','p','-C'],cwd=w,capture_output=True,check=True);assert b's VERIFIED' in q.stdout
            if v is True:
                e={tuple(p) for p in ev};bits=set();i=0
                for x in range(64):
                    for j in range(6):
                        y=x^(1<<j)
                        if x>y:continue
                        for t in (0,64):
                            i+=1
                            if (x+t,y+t) in e:bits.add(i)
                assert check_witness(bits,h,ds)==ev
            records.append(dict(case=case,holes=hex(h),status=v,evidence=ev,source_sha=sha(src.read_bytes()),cnf_sha=sha(raw)))
    runtime=round(cpu()-start,3)
    if args.record:dest.write_bytes(gzip.compress(json.dumps(dict(checked=records,cpu_s=runtime),separators=(',',':')).encode(),mtime=0))
    else:assert old==records
    print([(r['case'],r['status']) for r in records],runtime,flush=True)
if __name__=='__main__':main()
