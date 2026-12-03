import sys,json,time,subprocess,resource,hashlib,gzip,itertools,struct
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
def sha(f):
 with f.open('rb')as s:return hashlib.file_digest(s,'sha256').hexdigest()
def save(name,r,t,w):
 f=D/(name+'.json')
 if '--record'in sys.argv:
    y=dict(checked=r,cpu=cpu()-t,wall=time.monotonic()-w,peak_kib=max(resource.getrusage(k).ru_maxrss for k in [resource.RUSAGE_CHILDREN,resource.RUSAGE_SELF]))
    f.write_text(json.dumps(y,indent=1)+'\n')
 assert json.loads(f.read_text())['checked']==r
def prep(d):
 t=cpu();w=time.monotonic();d.mkdir(parents=True,exist_ok=True)
 src=J/'phase63/nextfaces/high-five.json'
 with (d/'data').open('w')as f:
    for e,m,n in json.loads(src.read_text()):
       print(*[m>>16*i&65535 for i in range(5)],file=f)
 high=json.load(gzip.open(J/'phase64/census/atlas132.json.gz'))['graphs']
 sp={tuple(sorted(w.bit_count()for w in g[:6]))for g in high}
 q=sorted({tuple(sorted(85-u-v for u,v in zip(a,z)))for a in sp for b in sp for z in itertools.permutations(b)})
 types=[list(v[2:])+[38,38]for v in q if min(v)==38 and v.count(38)==2]
 assert len(types)==7
 types.extend(list(v[2:])+[38,38]for v in q if min(v)==38 and v.count(38)>=3)
 assert len(types)==8 and types[-1]==[38,44,44,44,38,38]
 print(types,flush=True)
 with (d/'bank').open('w')as f:
    for g in high:print(*g[:7],file=f)
 subprocess.run(['g++','-std=c++20','-O3','-march=native',str(D/'rectangle.cpp'),'-o',str(d/'gen')],check=True)
 with (d/'data').open()as f:
    r=subprocess.run([d/'gen',d],stdin=f,check=True,stderr=subprocess.PIPE)
 text=r.stderr.decode().strip();print(text,flush=True)
 save('near',dict(q=types,bank=sha(d/'bank'),text=text,sha=[sha(d/f'near{i}')for i in range(8)]),t,w)
if __name__=='__main__':prep(Path(sys.argv[1]))

