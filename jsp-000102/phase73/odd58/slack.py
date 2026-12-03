"""Recompute slack cover."""
from run import *
def seal(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main(o):
 start=cpu();p=o.work
 stream=p/'out'
 assert seal(stream)==json.loads((D/'emit1.json').read_text())['checked']['stream_sha']
 base=json.loads(gzip.decompress((D.parent/'split58/cards.json.gz').read_bytes()))['checked']
 vals=''.join(' '.join(map(str,v[:6]))+'\n'for v in base)
 data=(str(len(base))+'\n'+vals).encode()
 code=o.code
 if not (p/code).exists() or (p/code).stat().st_mtime<(D/(code+'.cpp')).stat().st_mtime:
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D/(code+'.cpp'),'-o',p/code],check=True)
 dst=p/(o.name+'-rows')
 with dst.open('wb')as fd:
    r=subprocess.run([p/code,p/'bank',stream,str(o.limit)],input=data,check=True,stderr=subprocess.PIPE,stdout=fd,timeout=100)
 rows=r.stderr.decode().splitlines()
 print(rows[-4:],cpu()-start,flush=True)
 ck=dict(details=rows,size=dst.stat().st_size,hash=seal(dst))
 file=D/(o.name+'.json.gz')
 if o.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-start)).encode(),mtime=0))
 else:assert ck==json.loads(gzip.decompress(file.read_bytes()))['checked']
if __name__=='__main__':
 x=argparse.ArgumentParser();x.add_argument('work',type=Path);x.add_argument('--record',action='store_true')
 x.add_argument('--code',default='forest');x.add_argument('--name',default='bins')
 x.add_argument('--limit',type=int,default=5)
 main(x.parse_args())
