"""All viable larger-prism placements in the unique three-deficit row."""
from extra import *
def generate(d):
 t=local.cpu()
 from pathlib import Path
 src=runpy.run_path(str(HERE/'finish.py'))['source']()
 prep.old.compile(d,src);banks(d)
 F=physical(8)
 selected,book,start=setup(d)
 modes=[];which=[]
 for v,(rs,l,h,c)in enumerate(selected):
    for j,b,y in rs:
       if y+l>43:continue
       modes.append([1,43-l,21,21,21,21,23,25,*split(F[j],b^1)])
       which.append((v,j,b,y))
 inp='\n'.join(' '.join(map(str,c))for c in modes).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 print(len(res.stdout.splitlines()),len(res.stdout),len(modes),local.cpu()-t,flush=True)
 z=dict(src=hash(src),inp=hash(inp),which=list(map(list,which)),raw=res.stdout.decode())
 file=HERE/'exception8.gz'
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert z==json.load(gzip.open(file))['checked']
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:generate(Path(d))
