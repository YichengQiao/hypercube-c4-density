from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path.insert(0,str(T.parents[1]/'phase89/eleven'))
import eleven,large,flat89
from flat89 import *
def source():
 s,k=eleven.source()
 s=s.replace('dir[7]==11','dir[7]==13').replace('dir+8)<11','dir+8)<13')
 s=s.replace('dir[i]==11','dir[i]==13').replace('46-side','44-side')
 s=s.replace("leftsize>2&&n[j]==2","leftsize>1&&n[j]==1")
 s=s.replace("misses<2","misses<1").replace("misses==2","misses==1")
 k=k.split("int main(")[0].replace("uint16_t,13","uint16_t,14")
 return s,k+(T/'match.inc').read_text()
def compile89(d):
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,'-x','c++','-','-o',d/'flat'],input=''.join(source()).encode(),check=True)
 q=run.sources()['physical'].replace('==48','==44').replace('D[7]==9','D[7]==13').replace('D+8)==9','D+8)==13')
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,'-x','c++','-','-o',d/'physical'],input=q.encode(),check=True)
 large.build(d)
def bank(d,n,b):
 p=d/f'bank{n}-{b}'
 if not p.exists():
    with p.open('wb')as h:
       sp.run([d/'large',str(n),str(3*n-b//2)],stdout=h,stderr=sp.DEVNULL,check=True)
 return p.read_bytes()
def getbanks(d,m,a):
 if m<=3 or a*(15-m)<(44-a)*m:
    u=bank(d,m,a)
    v=bank(d,15-m,44-a)if u else b''
 else:
    v=bank(d,15-m,44-a)
    u=bank(d,m,a)if v else b''
 return u,v
def targets(m):
 return [6] if m==1 else list(range(max(0,6*m-m*(m-1)),6*m,2))
def init():
 flat89.P=T;flats.getbanks=getbanks
def main(o,d):
 init()
 if not o.reuse:
    if not o.pilot:run.build(d)
    compile89(d)
 for m in o.m:
    for a in targets(m):
       if o.a and a not in o.a:continue
       if o.cpu and cpu()>o.cpu:return
       if o.pilot:
          u,v=getbanks(d,m,a);n=m
          if len(v)<len(u):u,v,n=v,u,15-m
          if not u:continue
          x=v.splitlines(True);k=min(len(x),o.pilot)
          f=d/'test';f.write_bytes(u)
          raw=b''.join(x[(2*j+1)*len(x)//(2*k)]for j in range(k))
          z=sp.run([d/'flat',str(m),str(a),str(n),f],input=raw,capture_output=True,check=True)
          print(m,a,len(x),len(u.splitlines()),k,list(map(int,z.stderr.split())),round(z.stdout.count(b'\n')*len(x)/k),round(cpu(),2),flush=True)
       elif not work(d,m,a,o):return
if __name__=='__main__':
 if not __debug__:raise ValueError()
 p=argparse.ArgumentParser()
 p.add_argument('m',type=int,nargs='+',choices=range(1,8))
 p.add_argument('--dir',type=Path)
 p.add_argument('--a',type=int,nargs='+')
 p.add_argument('--record',action='store_true')
 p.add_argument('--reuse',action='store_true')
 p.add_argument('--pilot',type=int)
 p.add_argument('--cpu',type=int)
 o=p.parse_args()
 with tempfile.TemporaryDirectory()as temp:main(o,(o.dir or Path(temp)).resolve())
