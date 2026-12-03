"""Apply physical tight-chamber placements to each reading separately."""
from prep import *
def trial(d,kind,pre):
 m,book,cs,L=data(d,kind,pre)
 index={q:i for i,q in enumerate(book)}
 fixed=[]
 for j,r in enumerate(m):
    c=r[6];fixed.append((' '.join(map(str,(j,*(index[u]for u in r[:4]))))+' ',
                           ' '+' '.join(map(str,(38-c[1],38-c[0],40-c[3],40-c[2])))+'\n'))
 prior=[]
 with (d/'trial').open('w')as f:
    print(len(book),file=f)
    for u in book:print(*u,file=f)
    for k,((c,l),prices)in enumerate(zip(cs,L)):
       print(k,file=f)
       for z in c:print(*z,file=f)
       print(*l,file=f)
       active=[]
       for j,row in enumerate(m):
           v=[b[y]for y,b in zip(row,prices)]
           if sum(v)<=43:
               left,right=fixed[j];active.append(left+' '.join(map(str,v))+right)
       prior.append(len(active))
       print(len(active),file=f);f.writelines(active)
 local.build(d,'joint')
 with (d/'trial').open('r')as f:
    x=sp.run([d/'joint'],stdin=f,capture_output=True,check=True)
 tab=[list(map(int,r.split())) for r in x.stderr.splitlines()if r[0:1].isdigit()]
 assert len(tab)==len(prior)
 print('counts',len(prior),len(m),sum(prior),sum(len(r.split())-1 for r in x.stdout.splitlines()),flush=True)
 return x.stdout,dict(prior=prior,records=tab,indices=digest(repr(m).encode()),output=digest(x.stdout))
def main(d):
 t=cpu();w=time.monotonic()
 a,z=trial(d,1,json.load(gzip.open(HERE/'prices.json.gz')))
 f=HERE/'survived.gz';g=HERE/'sieve.json'
 report=dict(checked=z,cpu=cpu()-t,wall=time.monotonic()-w)
 if '--record'in sys.argv:
    f.write_bytes(gzip.compress(a,mtime=0));g.write_text(json.dumps(report)+'\n')
 else:assert gzip.decompress(f.read_bytes())==a and z==json.loads(g.read_text())['checked']
 print('cpu',report['cpu'])
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
