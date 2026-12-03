"""All labelled 247-edge horizontal fillings of the last near chart."""
from pathlib import Path
import gzip,hashlib,json,subprocess,sys,tempfile
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'near'))
from near import encode,check_witness,cnf,read,cpu,sha
def verify(record=False):
    t=cpu()
    book=read(D.parent/'balanced.json.gz')['charts']
    rows=[r for r in book if r['q']==[39,40,41,42,42,43] and r['sat']]
    assert len(rows)==1 and rows[0]['holes']=='0x124480180122480'
    r=rows[0]
    n,c=encode(int(r['holes'],16),r['q'])
    assert sha(cnf(n,c))==r['sha256']
    f=D/'models.json.gz'
    if record:
        from pysat.solvers import Solver
        ids=[]
        with Solver(name='cadical195',bootstrap_with=c)as s:
            while s.solve():
                a=s.get_model()[:384];s.add_clause([-z for z in a])
                ids.append([x for x in a if x>0])
    else:ids=read(f)['ids']
    assert len(ids)==len({tuple(a)for a in ids})==16
    graphs=[]
    for a in ids:
        assert len(a)==247 and all(1<=x<=384 for x in a)
        v=check_witness(set(a),int(r['holes'],16),r['q'])
        graphs.append(v)
        c.append([-i if i in set(a) else i for i in range(1,385)])
    form=cnf(n,c)
    if record:
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
            assert s.solve() is False
            proof='\n'.join(s.get_proof())+'\n'
    else:proof=read(f)['proof']
    log=dict(ids=ids,cnf=sha(form),proof=proof)
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        subprocess.run(['gcc','-O2',D.parents[2]/'proof/q6_recheck/drat-trim.c','-o',w/'checker'],check=True,capture_output=True)
        (w/'f').write_bytes(form)
        (w/'p').write_text(proof)
        ans=subprocess.run([w/'checker','f','p','-C'],cwd=w,check=True,capture_output=True)
        assert b's VERIFIED' in ans.stdout
    if record:f.write_bytes(gzip.compress(json.dumps(dict(checked=log,cpu_s=round(cpu()-t,3))).encode(),mtime=0))
    else:assert log==read(f)
    return graphs
if __name__=='__main__':
    t=cpu();a=verify('--record'in sys.argv)
    print(len(a),cpu()-t)
