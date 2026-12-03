from pathlib import Path
import gzip,json,sys,tempfile,subprocess,time,resource,argparse,hashlib
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN);return r.ru_utime+r.ru_stime+time.process_time()
def main(o):
 t=cpu()
 Q=[v for v in json.loads((D.parent/'near246/screen.json').read_text())['checked']['remaining']if min(v)==37]
 deck=json.loads(gzip.decompress((D.parent/'split58/cards.json.gz').read_bytes()))['checked']
 low=[[i,*v[:6]]for i,v in enumerate(deck)if all(a.bit_count()%2 for a in v[:5])]
 assert len(low)==13625
 inp=(str(len(Q))+'\n'+''.join(' '.join(map(str,v))+'\n'for v in Q+low)).encode()
 with tempfile.TemporaryDirectory()as tmp:
    p=o.work or Path(tmp)
    if not(p/o.code).exists():
       subprocess.run(['g++','-O3','-std=c++20','-march=native',D/(o.code+'.cpp'),'-o',p/o.code],check=True)
       (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
    begin=cpu();out=subprocess.check_output([p/o.code,p/'bank',str(o.step),o.export or p/'out'],input=inp,timeout=o.seconds)
    with (o.export or p/'out').open('rb')as f:sha=hashlib.file_digest(f,'sha256').hexdigest();size=f.tell()
 rows=[list(map(int,z.split()))for z in out.splitlines()]
 assert len(rows)==14 and all(r[2]==282240 for r in rows)
 counts=[sum(s)for s in zip(*rows)]
 assert size==38*counts[10]+2*counts[6]
 ck=dict(bytes=size,stream_sha=sha,step=o.step,rows=rows,totals=counts,input=hashlib.sha256(inp).hexdigest())
 fn=D/(o.code+str(o.step)+'.json')
 if o.record:fn.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-t,core_s=cpu()-begin),indent=2)+'\n')
 else:assert json.loads(fn.read_text())['checked']==ck
 print(counts,cpu()-t,cpu()-begin)
if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--work',type=Path)
 ap.add_argument('--step',type=int,default=1)
 ap.add_argument('--record',action='store_true')
 ap.add_argument('--seconds',type=int,default=500)
 ap.add_argument('--code',default='emit')
 ap.add_argument('--export',type=Path)
 main(ap.parse_args())
