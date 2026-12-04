"""Paired placement counts at the 103+105 prism split."""
from finish import *
def run(k,d):
 t=local.cpu();src=source()
 prep.old.compile(d,src);banks(d)
 V=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(k)]
 a=json.load(gzip.open(HERE/f'low{k}-large.json.gz'))['checked']['live']
 with (d/'atlas').open('ab')as fh:fh.write(gzip.decompress((ROOT/'phase74/near129/atlas.gz').read_bytes()))
 ins=[];results=defaultdict(list)
 for i,j,b,x,y in a:
    for s in range(2):ins.append([1,43-(x if s else y),*V[i][s],*F[j][s^b]])
 inp='\n'.join(' '.join(map(str,r))for r in ins).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 print(len(res.stdout),flush=True)
 for line in res.stdout.splitlines():
    n,s,*g=map(int,line.split());results[n].append(s)
 print(len(a),sum(map(len,results.values())),sum(sum(u+v<=43 for u in results[2*i]for v in results[2*i+1])for i in range(len(a))))
 z=dict(src=hash(src),inp=hash(inp),raw=res.stdout.decode(),orders=[s[2:8]for s in ins])
 file=HERE/f'list{k}-103.gz';t=local.cpu()-t
 print(t)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=t)).encode(),mtime=0))
 else:assert z==json.load(gzip.open(file))['checked']
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
