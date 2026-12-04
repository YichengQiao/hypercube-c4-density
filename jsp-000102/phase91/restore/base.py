from try2 import *
from run2 import digest
def solve(d,i,scope,secs,record=True):
 x=json.loads((d/'input').read_text())
 p=inp(d,2,x)
 h,r=engine.prepare_input(p,[i])
 ix=[j for j in r if scope==(max(p[0][j][5]))]
 if not ix:return
 f=T/f'b{i}g{scope}.gz'
 z=old.measure(d,h,r,ix,200000000,secs,i)
 z['checked']['source_sha256']=digest(source())
 z['ids']=ix
 print(z['checked']['rc'])
 if z['checked']['rc']==0:
    if record:
       assert not f.exists()
       f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==z['checked']
if __name__=='__main__':
 d=Path(sys.argv[1]);solve(d,*map(int,sys.argv[2:]))
