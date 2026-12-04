from model import *
from try2 import *
import model
from run2 import digest,sweep
P=Path(__file__).resolve().parent
def screen67(p):
 for x in p[4]:
    for j in list(x):
       z=p[0][j][4]
       if min(z[0]+z[2],z[1]+z[3])!=6:del x[j]
 return p
def quick(d,p,i,a,secs=50,lim=150000000):
 t=cpu()
 h,r=engine.prepare_input(p,[i])
 ix=sorted((j for j in r if max(p[0][j][5])==a),key=lambda j: p[0][j][:4])
 print(i,a,len(ix),max(45-sum(r[j][6:10]) for j in ix),flush=True)
 v=old.measure(d,h,r,ix,lim,secs,i)
 if v['checked']['rc']==0:
    v['checked']['source_sha256']=digest(model.source())
    v['ids']=ix
    key=P/f'b{i}x{a}.gz'
    if not key.is_file():key.write_bytes(gzip.compress(json.dumps(v).encode(),mtime=0))
    else:assert v['checked']==json.load(gzip.open(key))['checked']
 print(v['checked']['bank'])
 print([(r[0],r[3],r[4])for r in v['checked']['rows']if r[-1]][:10])
 print('cpu',cpu()-t)
if __name__=='__main__':
 d=Path(sys.argv[1]);d.mkdir(exist_ok=True)
 if not(d/'scan').is_file():old.compile(d,model.source())
 p=screen67(inp(d,2,json.load(gzip.open(T/'input.gz'))))
 for a in (1,2):quick(d,p,int(sys.argv[2]),a,55,750000000)
