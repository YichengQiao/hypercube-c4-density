"""One vertical edit, minimum incidence eleven, minimum short length 3 or 4."""
from pathlib import Path
import sys, importlib.util
T=Path(__file__).resolve().parent
sys.path.insert(0,str(T.parent/'nine'))
import flat89
from flat89 import *
spec=importlib.util.spec_from_file_location('single',T.parent/'single11/geo.py')
single=importlib.util.module_from_spec(spec);spec.loader.exec_module(single)
def compile89(d):
 single.make(d)
 q=run.sources()['physical'].replace('==48','==46').replace('D[7]==9','D[7]==11').replace('D+8)==9','D+8)==11')
 q=q.replace('&&e%8!=7','').replace('n[e/1024]++;','if(e%8!=7)n[e/1024]++;').replace('int high=', '''assert(n[0]+n[1]==14);
       for(int e:v)if(e%8==7)assert(deg[e/8]<=3&&deg[e/8+128]<=3);
       int high=''')
 sp.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',d/'phys'],input=q.encode(),check=True)
def bank(d,m,b):
 p=d/f'b{m}-{b}'
 if not p.is_file():
    with p.open('wb')as out:sp.run([d/'upper',str(m),str(3*m-b//2)],stdout=out,stderr=sp.DEVNULL,check=True)
 return p
def geo(d,n,a):
 m=14-n;b=46-a
 raw=bank(d,m,b).read_bytes()
 seeds=[m,b,raw.count(b'\n'),sha(raw)]
 f=d/f'flat{n}_{a}'
 with f.open('wb')as h:
    pr=sp.run([d/'go','1',str(m),str(a)],input=raw,stdout=h,stderr=sp.PIPE,check=True)
 trace=list(map(int,pr.stderr.split()))
 with f.open('rb')as h:phys=list(map(int,sp.check_output([d/'phys',str(n),str(a)],stdin=h).split()))
 assert phys[0]==phys[1]==trace[-1]
 return f,[seeds,trace,phys,sha(f.read_bytes())]
def targets(n):return list(range(12,6*n+1,2))
def init():
 flat89.P=T
 flat89.geo=geo
 flat89.targets=targets
def main(o,d):
 init()
 if not o.reuse:run.build(d);compile89(d)
 for n in o.n:
    for a in targets(n):
       if o.a and a not in o.a:continue
       if (o.cpu and cpu()>o.cpu) or not work(d,n,a,o):return
if __name__=='__main__':
 if not __debug__:raise ValueError()
 p=argparse.ArgumentParser()
 p.add_argument('n',type=int,nargs='+',choices=[3,4])
 p.add_argument('--a',type=int,nargs='+')
 p.add_argument('--dir',type=Path)
 p.add_argument('--record',action='store_true')
 p.add_argument('--reuse',action='store_true')
 p.add_argument('--cpu',type=int)
 o=p.parse_args()
 with tempfile.TemporaryDirectory()as temp:main(o,(o.dir or Path(temp)).resolve())
