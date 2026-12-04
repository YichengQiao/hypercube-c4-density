"""Complementary coverage for prism sizes 128/27 and 129/26."""
from exact import *
def run(k,d,spec):
 t=local.cpu();src=(HERE/'exact.cpp').read_text().encode()
 prep.old.compile(d,src)
 n={'small':101,'large':103}[spec]
 if n==101:
    bank=Path(sys.argv[3]).read_bytes()
    assert hash(bank)==json.loads((ROOT/'phase83/loose/101bank.json').read_bytes())['checked']['sha']
    corpus=b''.join(struct.pack('<8I',*r[:6],6*r[6],0)for r in struct.iter_unpack('<7I',bank))
 else:corpus=gzip.decompress((ROOT/'phase74/near129/atlas.gz').read_bytes())
 (d/'atlas').write_bytes(corpus)
 v=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(k)]
 a=json.load(gzip.open(HERE/f'exact{k}-{spec}.json.gz'))['checked']['live']
 inputs=[];labels=[]
 for i,j,b,x,y in a:
    q=v[i][0]
    if sum(q[:5])!=n or q[5]!=(27 if n==101 else 26):continue
    assert sum(q)<130
    inputs.append([x,43-y,*q,*F[j][b]])
    labels.append((i,j,b,y))
 inp='\n'.join(' '.join(map(str,r))for r in inputs).encode()
 def lim():
    cap=85 if '--limit' in sys.argv else 300
    resource.setrlimit(resource.RLIMIT_CPU,(cap,cap))
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True,preexec_fn=lim)
 keep=[[i,j,b,r,y]for (i,j,b,y),r in zip(labels,map(int,res.stdout.split()),strict=True)if r+y<=43]
 stats=list(map(int,res.stderr.split()))
 check=dict(input=hash(inp),src=hash(src),atlas=hash(corpus),scores=list(map(int,res.stdout.split())),stats=stats,live=keep)
 file=HERE/f'low{k}-{spec}.json.gz';cpu=local.cpu()-t
 print(stats,len(inputs),len(keep),cpu,flush=True)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=cpu)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d),sys.argv[2])
