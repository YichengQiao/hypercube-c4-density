"""Recompute the connected D=53 t=15 zero-loss exclusion."""
import hashlib,subprocess,tempfile,json,time,resource,sys
from pathlib import Path
import tight,field
H=Path(__file__).resolve().parent
B=H.parents[1]/'phase80/broad'
def audit(p):
 result={}
 for f in ['14','L0','m0','A0','t0','T0','f0','F0']:
  path=p/f
  digest=hashlib.sha256(path.read_bytes()).hexdigest()
  count=live=nodes=0
  with path.open()as r:
   for line in r:
    count+=1
    if f in ('A0','T0','F0'):
     x=line.split()
     live+=len(x)-3;nodes+=int(x[2])
    if f in ('m0','t0','f0'):live+=int(line.split(' ',2)[1])
  result[f]=dict(rows=count,live=live,nodes=nodes,sha256=digest)
 assert result['14']['sha256']==json.loads((B/'checked.json').read_text())['checked']['stages']['14']['shapes']
 assert [result[x]['live']for x in ('m0','A0','t0','T0','f0','F0')]==[2908222,5145,5145,200,200,0]
 tight.compress(p/'f0',p/'F0',p/'last')
 assert not (p/'last').stat().st_size
 return result
def replay(p):
 def cc(f,name):
  subprocess.run(['g++','-O3','-march=native','-std=c++20',f,'-o',p/name],check=True)
 def run(prog,args,o,i):
  with (p/i).open('rb')as a,(p/o).open('wb')as b:
   subprocess.run([p/prog,*map(str,args)],stdin=a,stdout=b,check=True)
 cc(B/'peel.cpp','p');cc(H/'last.cpp','l');cc(H/'mark.cpp','m')
 cc(H.parents[1]/'phase79/lights/local.cpp','a');tight.make(p);field.make(p)
 (p/'empty').touch()
 run('p',[14,26],'14','empty');run('l',[0],'L0','14');run('m',[],'m0','L0')
 run('a',[1,6],'A0','m0')
 tight.compress(p/'m0',p/'A0',p/'t0')
 run('tight',[1,12],'T0','t0')
 tight.compress(p/'t0',p/'T0',p/'f0')
 run('field',[1,18],'F0','f0')
 return audit(p)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 start=time.monotonic()
 if sys.argv[1:2]==['--collect']:
  print(json.dumps(audit(Path(sys.argv[2])),indent=2))
 else:
  with tempfile.TemporaryDirectory()as d:result=replay(Path(d))
  assert result==json.loads((H/'checked.json').read_text())
  u=resource.getrusage(resource.RUSAGE_CHILDREN)
  print(dict(verified=True,cpu=u.ru_utime+u.ru_stime+time.process_time(),wall=time.monotonic()-start,peak_kib=u.ru_maxrss))
