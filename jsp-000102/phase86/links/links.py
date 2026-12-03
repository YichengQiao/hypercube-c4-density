"""Use Python without optimization. --record saves the selected batch."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'q5'))
import pass1 as old
import tempfile,json,hashlib,gzip
def source():
 s=old.source().decode()
 s=s[:s.index('  int cp[4]; auto rec')]+(HERE/'visit.inc').read_text()+s[s.index('  bool live=prices'):]
 s=s.replace('<<"\\n";\n }','<<endl;\n }')
 s=s.replace('for(gap=0;gap<=maxgap;gap++){','''int used=0;
 for(auto row:r)for(int k:row.n)used=max(used,eps[k]);
 for(gap=0;gap<=used;gap++){''')
 return s.encode()
def keys(rows,m):
 ix=[j for j,v,x in json.loads((old.HERE/'summary.json').read_text())['open_rows']]
 assert len(ix)==278 and all(rows[j][0]==15 for j in ix)
 return {j:0 if max(m[j][5])==1 else 1 if 43-sum(rows[j][6:10])<4 else 2 for j in ix}
def run(d,k,limit,budget):
 t=old.cpu()
 head,rows,m=old.start(d)
 ix=[j for j,g in keys(rows,m).items() if g==k]
 s=source()
 old.compile(d,s)
 out=old.measure(d,head,rows,ix,limit,budget,k)
 out['checked']['source_sha256']=hashlib.sha256(s).hexdigest()
 out['cumulative_cpu']=old.cpu()-t
 old.save(HERE/('links%d.json.gz'%k),out)
if __name__=='__main__':
 k=int(sys.argv[1])
 limit=int(sys.argv[2])if '--record'in sys.argv else json.load(gzip.open(HERE/('links%d.json.gz'%k)))['checked']['limit']
 seconds=int(sys.argv[3])if '--record'in sys.argv else 600
 with tempfile.TemporaryDirectory()as d:run(Path(d),k,limit,seconds)
