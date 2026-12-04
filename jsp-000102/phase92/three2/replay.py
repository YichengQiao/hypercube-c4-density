from pathlib import Path
import json,zipfile,tempfile,subprocess,os,sys,time,resource
from hashlib import sha256
from model import groups,model,Solver
P=Path(__file__).resolve().parent
src=P.parents[2]/'proof/q6_recheck/drat-trim.c'
def H(data):return sha256(data).hexdigest()
def run(record=False):
    if not __debug__:raise ValueError
    start=time.monotonic()
    book=P/'index.json';proof=P/'proof.zip'
    refs=['forms.py','boards.py','model.py','replay.py']
    out={'sources':{name:H((P/name).read_bytes().replace(b'\r\n',b'\n'))for name in refs},
         'drat_trim_lf':H(src.read_bytes().replace(b'\r\n',b'\n')),'groups':[]}
    blocks=groups()
    assert len(blocks)==370 and sum(map(len,blocks))==6455
    with tempfile.TemporaryDirectory()as t,zipfile.ZipFile(proof,'x'if record else 'r',compression=zipfile.ZIP_DEFLATED)as z:
        ex=Path(t)/'drat-trim';cnf=Path(t)/'f.cnf';drat=Path(t)/'d.drat'
        subprocess.run(['gcc','-O2',src,'-o',ex],check=True)
        for idx,b in enumerate(blocks):
            name=str(idx)+'.drat'
            c,n=model(b)
            f=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
            cnf.write_bytes(f)
            if record:
                with Solver(name='g4',bootstrap_with=c,with_proof=True)as s:
                    s.conf_budget(100000)
                    assert s.solve_limited()==False,idx
                    p=[r for r in s.get_proof() if not r.startswith('d')]
                if not p or p[-1]!='0':p.append('0')
                raw=('\n'.join(p)+'\n').encode()
                z.writestr(name,raw)
            else:raw=z.read(name)
            drat.write_bytes(raw)
            a=subprocess.run([ex,cnf,drat,'-f'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            assert a.returncode==0 and b's VERIFIED'in a.stdout,(idx,a.stdout[-200:])
            out['groups'].append(dict(id=idx,kind=[list(z)for z in b[0][0][0]],count=len(b),rows=H(json.dumps(b).encode()),variables=n,clauses=len(c),cnf=H(f),drat=H(raw),bytes=len(raw)))
        assert len(z.namelist())==len(blocks)
    out['archive']=H(proof.read_bytes())
    if record:book.write_text(json.dumps(out,indent=2)+'\n')
    else:assert out==json.loads(book.read_text())
    a=resource.getrusage(resource.RUSAGE_CHILDREN);b=resource.getrusage(resource.RUSAGE_SELF)
    wall=time.monotonic()-start
    print(dict(boards=6455,formulas=len(blocks),proof_size=proof.stat().st_size,cpu=a.ru_utime+a.ru_stime+b.ru_utime+b.ru_stime,wall=wall,peak_kib=max(a.ru_maxrss,b.ru_maxrss)))
if __name__=='__main__':run('--record'in sys.argv)
