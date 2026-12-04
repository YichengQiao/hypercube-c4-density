from zero import *
import struct
def banks(d):
 with (d/'atlas').open('wb')as file:
    for j in range(18,22):
       file.write(gzip.decompress((ROOT/f'phase73/atlas/u{j}.gz').read_bytes()))
    for s in (131,132):
       for row in json.load(gzip.open(ROOT/f'phase64/census/atlas{s}.json.gz'))['graphs']:
           file.write(struct.pack('<8I',*row))
def split(w,b):
 return [sum((w>>(64*j+2*p+b)&1)<<p for p in range(32))for j in range(1,7)]
def run(k,d,spec):
 t=local.cpu();src=(HERE/'exact.cpp').read_text().encode()
 prep.old.compile(d,src);banks(d)
 v=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(k)]
 a=json.load(gzip.open(HERE/f'zero{k}.json.gz'))['checked']['live']
 inputs=[];labels=[]
 for i,j,b,x,y in a:
    u=sum(v[i][0][:5]);chosen=u==103
    if (spec=='small')==chosen:continue
    if spec=='pilot'and i%17:continue
    s=int(sum(v[i][0])<130)
    assert sum(v[i][s])>=130 and sum(v[i][1-s])<130
    inputs.append([y if s else x,43-(x if s else y),*v[i][s],*F[j][b^s]])
    labels.append((i,j,b,x,y,s))
 inp='\n'.join(' '.join(map(str,r))for r in inputs).encode()
 def lim():resource.setrlimit(resource.RLIMIT_CPU,(390,390) if '--record' in sys.argv else (1200,1200))
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True,preexec_fn=lim)
 keep=[]
 for (i,j,b,x,y,s),r in zip(labels,map(int,res.stdout.split()),strict=True):
    if s:y=r
    else:x=r
    if x+y<=43:keep.append([i,j,b,x,y])
 stats=list(map(int,res.stderr.split()))
 check=dict(input=hash(inp),src=hash(src),atlas=hash((d/'atlas').read_bytes()),scores=list(map(int,res.stdout.split())),stats=stats,live=keep)
 file=HERE/f'exact{k}-{spec}.json.gz';cpu=local.cpu()-t
 print(stats,len(inputs),len(keep),cpu,flush=True)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=cpu)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d),sys.argv[2])
