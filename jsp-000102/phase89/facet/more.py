"""Retry only open groups, keeping all search cutoffs live."""
from column import *
def setkeys(stage,k=9):
 names=[p.name for p in sorted(HERE.glob(f'column{k}-*.gz'))]
 for prev in range(1,stage):names+= [p.name for p in sorted(HERE.glob(f'more{k}-{prev}-*gz'))]
 rows={}
 for name in names:
    for row in json.load(gzip.open(HERE/name))['checked']['rows']:
        rows[row[0]]=row
 return [k for k,r in rows.items()if not r[1]or r[-1]]
def extra(stage):
 s=src()
 swaps=[('stop=3000000;', 'stop=160000000;'),
        ('out.size()>100000','out.size()>800000'),
        ('visits>3000','visits>200000'),
        ('cross>2000000','cross>8000000')]
 for a,b in swaps:
    assert s.count(a.encode())==1
    s=s.replace(a.encode(),b.encode())
 return s
def go(d,stage,begin,end):
 t=local.cpu();s=extra(stage);prep.old.compile(d,s)
 k=8 if '--eight'in sys.argv else 9
 keys=setkeys(stage,k)
 order,inp=info(k,d,begin,end,keys)
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(150,150)if '--record'in sys.argv else(1000,1000))
 with (d/'input').open('wb')as f:f.write(inp)
 with (d/'input').open('rb')as f,(d/'log').open('wb')as err:
    proc=sp.Popen([d/'scan'],stdin=f,stdout=sp.PIPE,stderr=err,preexec_fn=limit)
    rows=[]
    for line in proc.stdout:
        print(line.decode().rstrip(),flush=True)
        rows.append(list(map(int,line.split())))
 rc=proc.wait()
 if rc==-9:
    end=begin+len(rows)
    order,inp=info(k,d,begin,end,keys)
 else:assert not rc,(d/'log').read_text()[-1000:]
 assert [r[0]for r in rows]==order
 open_=(d/'log').read_text().splitlines()[:sum(r[-1]for r in rows)]
 check=dict(src=hash(s),inp=hash(inp),rows=rows,open=open_)
 f=HERE/f'more{k}-{stage}-{begin}-{end}.gz';elapsed=local.cpu()-t
 print(len(rows),list(map(sum,zip(*rows))),elapsed)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=elapsed)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:go(Path(d),*map(int,sys.argv[1:4]))
