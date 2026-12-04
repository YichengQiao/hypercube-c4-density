from model import *
from try2 import *
import importlib.util,math
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("pilot_test",P/"test.py")
test=importlib.util.module_from_spec(spec)
spec.loader.exec_module(test)
def physical(d):
 x=json.load(gzip.open(P/"bases.gz"))
 assert x['F']==products(2)
 return test.screen67(inp(d,2,x))
def cost(d):
 p=physical(d)
 plans=[]
 for i in range(60):
    h,r=engine.prepare_input(p,[i])
    vals=[(max(p[0][j][5]),45-sum(v[6:10]))for j,v in r.items()]
    costs=[sum(math.comb(k+4,4)for j,k in vals if j==g)for g in (1,2)]
    worst=[max(k for j,k in vals if j==g)for g in (1,2)]
    plans.append([i,len(vals),*worst,*costs])
 return sorted(plans,key=lambda v:v[-2]+3*v[-1])
def run(d):
 a='--record'in sys.argv
 t=cpu()
 x=screen(d,2,0,60)
 f=P/'bases.gz'
 if a:
    assert not f.exists()
    f.write_bytes(gzip.compress(json.dumps(x).encode(),mtime=0))
 else:assert json.load(gzip.open(f))==x
 print('prep CPU',cpu()-t)
 y=cost(d);print(y,flush=True)
 f=P/'plans.json'
 if a:
    assert not f.exists()
    f.write_text(json.dumps(y)+'\n')
 else:assert json.loads(f.read_text())==y
 print('total CPU',cpu()-t)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as tmp:run(Path(tmp))
