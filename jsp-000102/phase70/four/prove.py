from rebuild import *
from tail import model
def inputs():return json.loads((D/'boards.json').read_bytes())['checked']
def dimacs(n,C):return (f'p cnf {n} {len(C)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in C)).encode()
def prepare(tmp,record=False,lr=False):
    src=J.parent/'proof/q6_recheck/drat-trim.c'
    subprocess.run(['gcc','-O2',src,'-o',tmp/'c'],check=True,capture_output=True)
    inp=inputs();path=D/'proofs.json.gz'
    if not record:old=json.loads(gzip.decompress(path.read_bytes()))
    data=[];conf=0
    for j,id in enumerate(inp['reps']):
        row=inp['triples'][id];n,cs=model(row);raw=dimacs(n,cs)
        if record:
            from pysat.solvers import Solver
            with Solver(name='glucose4',bootstrap_with=cs,with_proof=True)as s:
                s.conf_budget(10000);assert s.solve_limited() is False
                count=s.accum_stats()['conflicts'];drat='\n'.join(s.get_proof())+'\n'
        else:drat=old[j]['trace'];count=old[j]['conflicts']
        conf+=count
        item=dict(id=id,variables=n,clauses=len(cs),cnf=sha(raw),proof=sha(drat.encode()),conflicts=count,trace=drat)
        if not record:assert item==old[j]
        data.append(item)
        (tmp/'cnf').write_bytes(raw);(tmp/'proof').write_bytes(drat.encode())
        cmd=[tmp/'c',tmp/'cnf',tmp/'proof']+(['-L',tmp/'lr'] if lr else [])
        result=subprocess.run(cmd,check=True,capture_output=True)
        assert b's VERIFIED' in result.stdout
        yield id,row,raw,(tmp/'lr').read_bytes() if lr else None
    if record:path.write_bytes(gzip.compress(packed(data),mtime=0))
    else:assert old==data
def run(record):
    t=cpu()
    with tempfile.TemporaryDirectory()as temp:ids=[r[0]for r in prepare(Path(temp),record)]
    blob=(D/'proofs.json.gz').read_bytes();data=json.loads(gzip.decompress(blob))
    ck=dict(reps=ids,sha256=sha(blob),bytes=len(blob),conflicts=sum(r['conflicts']for r in data),verified=len(data))
    out=D/'proved.json';secs=round(cpu()-t,3)
    if record:out.write_bytes(packed(dict(checked=ck,cpu_s=secs))+b'\n')
    else:assert ck==json.loads(out.read_bytes())['checked']
    print(ck,secs)
if __name__=='__main__':run('--record' in sys.argv)

