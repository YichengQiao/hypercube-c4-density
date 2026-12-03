from prices6 import *
import sieve
def run(d,record=False):
 st=prep.cpu()
 raw,v=sieve.trial(d,6,json.load(gzip.open(HERE/'prices.json.gz')))
 f=HERE/'survived.gz';s=HERE/'sieve.json'
 if record:
    f.write_bytes(gzip.compress(raw,mtime=0))
    s.write_text(json.dumps(dict(checked=v,cpu=prep.cpu()-st))+'\n')
 else:assert v==json.loads(s.read_text())['checked']and raw==gzip.decompress(f.read_bytes())
 print('cpu',prep.cpu()-st)
if __name__=='__main__':
 import tempfile
 with tempfile.TemporaryDirectory()as t:run(Path(t),'--record'in sys.argv)
