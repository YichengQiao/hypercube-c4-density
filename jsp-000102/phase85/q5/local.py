"""Local 32-site omission minima, exact for requested gap value."""
from pathlib import Path
import json,gzip,hashlib,sys,itertools as it,time,resource,subprocess as sp
from collections import Counter,defaultdict
D=Path(__file__).resolve().parent
A=D.parents[1]/'phase80/facet'
def data():
 c=json.load(gzip.open(D.parents[1]/'phase84/spectrum/exact.json.gz'))['5']
 for r,z in c:
  for m in z:
   x=[a|b<<32 for a,b in zip(r[:6],r[6:])]+[m]
   yield [tuple(sum((w>>(t*4+k)&1)<<t for t in range(16))for w in x[2:])for k in range(4)]
def cpu():
 s=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+s.ru_utime+s.ru_stime
def build(d,name='local'):
 s=(A/'single.cpp').read_text().split('int main(int ac')[0].replace('int want=popcount(h)==3?41:39;', 'int want=36+2*popcount(h)-gap;').replace('void lessChart','int gap;\nvoid lessChart')
 if name=='adjacent':s+=(D/'price.cpp').read_text().split('int main(')[0]
 sp.run(['g++','-std=c++20','-march=native','-O3','-I'+str(A),'-I'+str(D),'-x','c++','-','-o',d/name],input=(s+(D/(name+'.cpp')).read_text()).encode(),check=True)
def scan(d,k,run):
 t=cpu();w=time.monotonic()
 a=''.join(' '.join(map(str,g))+'\n' for r in data()for g in r).encode()
 z=sp.run([d/'local',str(k)]+(['run']if run else[]),input=a,stdout=sp.PIPE,check=True)
 (d/f'c{k}').write_bytes(z.stdout)
 print(k,cpu()-t,time.monotonic()-w,hashlib.sha256(z.stdout).hexdigest(),flush=True)
if __name__=='__main__':
 d=Path(sys.argv[1]);d.mkdir(parents=True,exist_ok=True)
 if sys.argv[2]=='prep':build(d)
 else:scan(d,int(sys.argv[2]),'--run'in sys.argv)
