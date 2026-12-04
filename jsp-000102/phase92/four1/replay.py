from pathlib import Path
import gzip,json,zipfile,tempfile,subprocess,os,sys,time,resource
from hashlib import sha256
from model import groups,model,Solver
P=Path(__file__).resolve().parent
src=P.parents[2]/'proof/q6_recheck/drat-trim.c'
def H(data):return sha256(data).hexdigest()
def run(F,record=False):
    if not __debug__:raise ValueError
    start=time.monotonic()
    book=P/f'index{F}.json.gz';proof=P/f'proof{F}.zip'
    refs=['roles.py','model.py','replay.py']
    out={'sources':{name:H((P/name).read_bytes().replace(b'\r\n',b'\n'))for name in refs},
         'drat_trim_lf':H(src.read_bytes().replace(b'\r\n',b'\n')),'groups':[]}
    blocks=groups(F)
    assert (len(blocks),sum(map(len,blocks)))=={2:(267,512),3:(749,4180),4:(59,1036)}[F]
    pending=[]
    with tempfile.TemporaryDirectory()as t,zipfile.ZipFile(proof,'x'if record else 'r',compression=zipfile.ZIP_DEFLATED)as z:
        ex=Path(t)/'drat-trim';cnf=Path(t)/'f.cnf';drat=Path(t)/'d.drat'
        subprocess.run(['gcc','-O2',src,'-o',ex],check=True)
        for idx,b in enumerate(blocks):
            name=str(idx)+'.drat'
            if idx%100==0:print(F,idx,pending,flush=True)
            c,n=model(b)
            f=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
            cnf.write_bytes(f)
            if record:
                with Solver(name='g4',bootstrap_with=c,with_proof=True)as s:
                    s.conf_budget(10000)
                    m=s.solve_limited()
                    if m!=False:
                        print('open',idx,m,flush=True);pending.append(idx)
                        continue
                    p=[r for r in s.get_proof() if not r.startswith('d')]
                if not p or p[-1]!='0':p.append('0')
                raw=('\n'.join(p)+'\n').encode()
                z.writestr(name,raw)
            else:
                if name not in z.namelist():
                    pending.append(idx);continue
                raw=z.read(name)
            drat.write_bytes(raw)
            a=subprocess.run([ex,cnf,drat,'-f'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            assert a.returncode==0 and b's VERIFIED'in a.stdout,(idx,a.stdout[-200:])
            out['groups'].append(dict(id=idx,kind=list(b[0][0]),count=len(b),rows=H(json.dumps(b).encode()),variables=n,clauses=len(c),cnf=H(f),drat=H(raw),bytes=len(raw)))
        assert len(z.namelist())+len(pending)==len(blocks)
    assert not pending, pending
    out['pending']=pending
    out['archive']=H(proof.read_bytes())
    if record:book.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
    else:assert out==json.loads(gzip.decompress(book.read_bytes()))
    a=resource.getrusage(resource.RUSAGE_CHILDREN);b=resource.getrusage(resource.RUSAGE_SELF)
    wall=time.monotonic()-start
    print(dict(boards=sum(map(len,blocks)),formulas=len(blocks),proof_size=proof.stat().st_size,cpu=a.ru_utime+a.ru_stime+b.ru_utime+b.ru_stime,wall=wall,peak_kib=max(a.ru_maxrss,b.ru_maxrss)))
if __name__=='__main__':run(int(sys.argv[1]),'--record'in sys.argv)
