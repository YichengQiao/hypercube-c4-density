"""Compare exact statistics with full-bank CPU searches on a fixed sample."""
from deficit import *
def test(d,k):
 t=cpu();w=time.monotonic()
 z=json.loads((D/f'far{k}.json').read_text())['checked']
 n=z['n']
 ids=set(range(0,n,421));ids.add(z['best'][0]);ids.update(z['left'])
 f=d/f'far{k}'; assert sha(f)==z['sha']
 q=quotas()[k-10];inp=(' '.join(str(85-h)for h in q)+'\n').encode()
 with f.open()as a:desired=[list(map(int,s.split()))for i,s in enumerate(a)if i in ids]
 with(d/f'near{k}').open('rb')as g:
    buf=bytearray(inp)
    for i in sorted(ids):
       g.seek(i*56);buf.extend(g.read(56))
 r=subprocess.run([d/'host',d/'bank','64','cpu'],input=bytes(buf),capture_output=True,check=True)
 for j,(x,y)in enumerate(zip(desired,r.stdout.splitlines(),strict=True)):
    row=list(map(int,y.split()))
    assert row[0]==j and all(row[i]==x[i]for i in (1,3,4,6,7,8,9,10))
 assert len(ids)==len(desired)
 save('sample'+str(k),dict(n=len(desired),source=z['sha'],output=hashlib.sha256(r.stdout).hexdigest()),t,w)
 print(k,len(desired))
if __name__=='__main__':test(Path(sys.argv[1]),int(sys.argv[2]))

