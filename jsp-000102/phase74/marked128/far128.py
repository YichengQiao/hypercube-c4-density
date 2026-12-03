from pair import *
sys.path.insert(0,str(J/'phase73/odd58'))
from alternate import build,source
def run(o):
 t=cpu();wall=time.monotonic();p=o.work
 if not(p/'other').exists() or o.force:build(p,o.include,bool(o.ptx))
 bank=p/'bank';bank.write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
 tag='c%d-%d'%(o.sector,o.bound)
 ref=load(D/(tag+'.json'))['checked'];assert seal(p/tag)==ref['sha']
 n=ref['stat'][6];sums=[0,0,0];missing=[];sha=hashlib.sha256()
 with (p/tag).open('rb')as f:
    offset=0
    while data:=list(itertools.islice(f,75000)):
       encoded=b''.join(data)
       log=p/f'{tag}-{offset}-{hashlib.sha256(encoded).hexdigest()}.txt'
       if o.resume and log.exists():out=log.read_bytes()
       else:
           out=subprocess.check_output([p/'other',bank,'90',o.ptx or 'cpu'],input=encoded,timeout=o.cap+wall-time.monotonic())
           if o.resume:log.write_bytes(out)
       rows=out.splitlines();assert len(rows)==len(data)
       for j,s in enumerate(rows):
           i,*vals=map(int,s.split());assert i==j and len(vals)==3
           for k,x in enumerate(vals):sums[k]+=x
           sha.update((' '.join(map(str,[offset+i]+vals[:2]))+'\n').encode())
           if vals[-1]:missing.append([offset+i,vals[-1]])
       offset+=len(rows);print(tag,offset,sums,cpu()-t,flush=True)
 assert n==offset
 ck=dict(rows=n,input=ref['sha'],bank=seal(bank),sums=sums,missing=missing,sha=sha.hexdigest())
 obj=dict(checked=ck,cpu_s=cpu()-t,wall_s=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
          source=hashlib.sha256(source().encode()).hexdigest(),ptx=seal(o.ptx)if o.ptx else None)
 dst=D/('far'+tag+'.json')
 if o.record:dst.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert load(dst)['checked']==ck
if __name__=='__main__':
 x=argparse.ArgumentParser();x.add_argument('work',type=Path);x.add_argument('sector',type=int)
 x.add_argument('--bound',type=int,default=13);x.add_argument('--cap',type=int,default=110)
 x.add_argument('--resume',action='store_true')
 x.add_argument('--ptx',type=Path);x.add_argument('--force',action='store_true');x.add_argument('--record',action='store_true')
 x.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
 run(x.parse_args())
