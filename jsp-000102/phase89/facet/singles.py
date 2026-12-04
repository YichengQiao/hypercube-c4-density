"""Concrete large-prism placements for all surviving 6+7 cases.""" 
from finish import *
def run(k,d):
 t=local.cpu()
 src=source()
 prep.old.compile(d,src);banks(d)
 v=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=physical(k)
 a=json.load(gzip.open(HERE/f'repeat{k}.gz'))['checked']['live']
 modes=[]
 for i,j,b,h,x,y in a:
    s=int(sum(v[i][0])<130)
    modes.append([1,43-y,*v[i][s],*split(F[j],b^s)])
 inp='\n'.join(' '.join(map(str,c))for c in modes).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 print(len(res.stdout.splitlines()),len(res.stdout),flush=True)
 z=dict(src=hash(src),inp=hash(inp),modes=modes,raw=res.stdout.decode())
 file=HERE/f'single{k}.gz';t=local.cpu()-t
 print(len(modes),t,flush=True)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=t)).encode(),mtime=0))
 else:assert z==json.load(gzip.open(file))['checked']
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(8 if '--eight'in sys.argv else 9,Path(d))
