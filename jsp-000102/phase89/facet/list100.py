"""All viable 132-prism placements after the 100+108 price bounds."""
from finish import *
from build import pack
def run(k,d):
 t=local.cpu()
 src=source()
 prep.old.compile(d,src);banks(d)
 v=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=physical(k)
 a=[r for r in json.load(gzip.open(HERE/f'exact{k}-small.json.gz'))['checked']['live']
    if sum(v[r[0]][0][:5])==100]
 inp='\n'.join(' '.join(map(str,[1,43-x,*v[i][1],*split(F[j],1-b)]))for i,j,b,x,y in a).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 print(len(res.stdout.splitlines()),len(res.stdout),flush=True)
 def recover(n,s,g):
    i,j,b,x,y=a[n]
    assert y<=s
    r=tuple(sorted(range(6),key=lambda b:v[i][1][b]))
    return [i,j,b,x,s,*convert(tuple(g),r)]
 @lru_cache(None)
 def convert(g,r):
    return pack(physical_edges(g,[r.index(i)for i in range(6)]),6)
 rows=[recover(a,b,g)for a,b,*g in [list(map(int,r.split()))for r in res.stdout.splitlines()]]
 z=dict(src=hash(src),inp=hash(inp),raw=hash(res.stdout),rows=rows)
 file=HERE/f'list{k}-100.gz';t=local.cpu()-t
 print(len(rows),len({tuple(r[-6:])for r in rows}),t,flush=True)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=t)).encode(),mtime=0))
 else:assert z==json.load(gzip.open(file))['checked']
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
