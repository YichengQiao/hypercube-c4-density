from anchor import *
def remaining():
    records={}
    for st in ('anchor','hash','joined'):
       for path in sorted(HERE.glob(st+'8-*.gz')):
          for r in json.load(gzip.open(path))['checked']['rows']:records[r[0]]=r[1]
    return [r for r,x in records.items()if not x]
def data(d,rare=False):
 prices={tuple(r[:-1]):r[-1] for r in json.load(gzip.open(HERE/'reprice8.gz'))['checked']['rows']}
 start,entries=inp(d,prices);start=start.rsplit('0\n',1)[0]
 wanted=remaining()
 rows={}
 for r in wanted:
    a=entries[r].splitlines()
    j,l,h,n,*f=map(int,a[0].split())
    assert j==r
    H=[tuple(map(int,z.split()))for z in a[1:n+1]]
    B=[z for z in H if (z[1]==43-h)==rare]
    assert B
    b=43-min(q[1]for q in B)
    rows[r]=[[r,l,b,len(B),*f],*B,*[list(map(int,z.split()))for z in a[n+1:]]]
 return start,rows
def run(d):
 t=local.cpu();s=joined()
 prep.old.compile(d,s)
 start,E=data(d)
 inp=(start+'\n'.join(' '.join(map(str,r))for group in E.values()for r in group)).encode()
 res=sp.run([d/'scan'],input=inp,capture_output=True,check=True)
 rows=[list(map(int,r.split()))for r in res.stdout.splitlines()]
 assert list(E)==[r[0]for r in rows]
 check=dict(src=hash(s),inp=hash(inp),rows=rows)
 f=HERE/'ultra8.json';elapsed=local.cpu()-t
 print(rows,elapsed,flush=True)
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=check,cpu=elapsed),indent=2)+'\n')
 else:assert json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(Path(d))
