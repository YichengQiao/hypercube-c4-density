from components import *
sys.path.insert(0,str(J/'phase87/q1'))
import prep
prep.Q[6]=(41,42,42,43,51)
def words(kind):
 assert kind==6
 return [g for ids,n,g,checks in partition()]
prep.words=words
def load(d):
 return prep.data(d,6,json.load(gzip.open(HERE/'prices.json.gz')))
if __name__=='__main__':
 st=prep.cpu()
 import tempfile
 with tempfile.TemporaryDirectory()as d:
    obj=prep.get(Path(d),6)
 path=HERE/'prices.json.gz'
 if '--record'in sys.argv:path.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
 else:assert obj==json.load(gzip.open(path))
 print('CPU',prep.cpu()-st)
