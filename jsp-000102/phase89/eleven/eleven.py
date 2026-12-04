"""Full words with eleven crossing defects and two common slots."""
from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path.insert(0,str(T.parent/'nine'))
from flat89 import *
def source():
 s,k=flats.source(True)
 s=s.replace('dir[7]==9','dir[7]==11').replace('dir+8)<9','dir+8)<11')
 s=s.replace('dir[i]==9','dir[i]==11').replace('48-side','46-side')
 s=s.replace('if(min(side[i],46-side[i])<16 || n[j]==3)return;', 'if(leftsize>2&&n[j]==2)return;')
 s=s.replace('misses<3','misses<2').replace('misses==3','misses==2')
 k=k.replace('uint16_t,11','uint16_t,13')
 k=k.replace('for(int j=1;j<n;j++)if(j!=i)','').replace('1|(1<<i)|(1<<j)','1|(1<<i)')
 k=k.replace('key(b[i],b[j],0)','b[i]')
 k=k.replace('i<m-2','i<m-1').replace('j<m-1','j<m')
 # A failed lookup must still clear present[] at the end of the anchor-pair loop.
 k=k.replace('for(int k=j+1;k<m;k++)','for(int once=0;once<1;once++)').replace('|(1<<k)','').replace('+unit(u[k]%8)','')
 k=k.replace('key(u[j],u[k],0)','u[j]').replace('+119*ones','+117*ones').replace('overlap==3','overlap==2')
 return s,k
def compile89(t):
 s,k=source()
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,'-x','c++','-','-o',t/'flat'],input=(s+k).encode(),check=True)
 q=run.sources()['physical'].replace('==48','==46').replace('D[7]==9','D[7]==11').replace('D+8)==9','D+8)==11')
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,'-x','c++','-','-o',t/'physical'],input=q.encode(),check=True)
 u=(J/'phase81/axis/upper.cpp').read_text()
 u=u.replace(' Shapes layer', ''' if(L==13&&target==21){
   minc[11]=16;
   for(int i=11;i>=2;i--)minc[i-1]=minc[i]-2*minc[i]/i;
 }
 Shapes layer''')
 sp.run(['g++','-O3','-march=native','-std=c++20','-I',P,'-x','c++','-','-o',t/'extra'],input=u.encode(),check=True)
def bank(d,n,b):
 return sp.check_output([d/'extra',str(n),str(3*n-b//2)],stderr=sp.DEVNULL)
def getbanks(d,m,a):
 # Generate first the side with high score per edit. Avoid large runs on an empty side.
 if (m==3 and a<=10) or a*(15-m)<(46-a)*m:
    u=bank(d,m,a)
    v=bank(d,15-m,46-a)if u else b''
 else:
    v=bank(d,15-m,46-a)
    u=bank(d,m,a)if v else b''
 return u,v
def targets(m):
 return [10,12] if m==2 else list(range(max(0,46-6*(15-m)),min(46,6*m)+1,2))
def init():
 import flat89
 flat89.targets=targets
 flat89.P=T
 flats.getbanks=getbanks
def main(o,d):
 init()
 if not o.reuse:
    run.build(d)
    compile89(d)
 for m in o.m:
    for a in targets(m):
       if o.a and a not in o.a:continue
       if (o.cpu and cpu()>o.cpu)or not work(d,m,a,o):return
if __name__=='__main__':
 if not __debug__:raise ValueError()
 p=argparse.ArgumentParser()
 p.add_argument('m',type=int,nargs='+',choices=[2,3,4,5,6,7])
 p.add_argument('--a',type=int,nargs='+')
 p.add_argument('--dir',type=Path)
 p.add_argument('--record',action='store_true')
 p.add_argument('--reuse',action='store_true')
 p.add_argument('--cpu',type=int)
 o=p.parse_args()
 with tempfile.TemporaryDirectory()as temp:main(o,(o.dir or Path(temp)).resolve())
