from groups import *
sys.path.insert(0,str(HERE.parent/'q1'))
import prep
def words(kind):
 assert kind==3
 return [g for k,n,h,c in partition()for g in (h,swap(h))]
prep.words=words
def load(d):
 return prep.data(d,3,json.load(gzip.open(HERE/'prices.json.gz')))
if __name__=='__main__':
 st=prep.cpu()
 import tempfile
 with tempfile.TemporaryDirectory()as d:
    obj=prep.get(Path(d),3)
 path=HERE/'prices.json.gz'
 if '--record'in sys.argv:path.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
 else:assert obj==json.load(gzip.open(path))
 print('CPU',prep.cpu()-st)
