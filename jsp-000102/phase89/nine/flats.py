"""Sample remaining flat splits by indexing one shore on three anchors."""
from three import *
def source(strong=False):
 s=sources()['three'].split('// Fix all twelve')[0]
 pre='''if(dir[i]==9){
      int j=n[0]>n[1],v=j?side[i]:48-side[i];
      if(min(side[i],48-side[i])<16 || n[j]==3)return;
      if(n[0]+n[1]==15 && make_pair(n[j],v)<make_pair(leftsize,weight))return;
    }
    '''
 s=s.replace('int weight=-1;', 'int leftsize=-1,weight=-1;')
 s=s.replace('\n    }\n  vector<int>sites;', '\n    '+pre+'}\n  vector<int>sites;')
 s=s.replace('++G;', 'for(int x:sites)if(x<128&&pc(st[x])==4&&pc(st[x+128])==3)return; ++G;')
 if strong:s=s.replace('++G;', (P/'transfer.inc').read_text()+'\n ++G;')
 k=(J/'phase88/flat/anchor.cpp').read_text().replace('array<uint16_t,8>;','array<uint16_t,11>;')
 k=k.replace('geometry();weight=','geometry();leftsize=atoi(av[1]);weight=')
 k=k.replace('for(int k=1;k<j;k++)if(k!=i)','')
 k=k.replace('1|(1<<i)|(1<<j)|(1<<k)','1|(1<<i)|(1<<j)')
 k=k.replace('key(b[i],b[j],b[k])','key(b[i],b[j],0)')
 k=k.replace('m==8?', 'm>7?').replace('n==8?', 'n>7?')
 k=k.replace('i<m-3','i<m-2').replace('j<m-2','j<m-1')
 k=k.replace('k<m;k++)for(int l=k+1;l<m;l++)','k<m;k++)')
 k=k.replace('|(1<<l)','').replace('+unit(u[l]%8)','').replace('key(u[j],u[k],u[l])','key(u[j],u[k],0)')
 k=k.replace('+121*ones','+119*ones').replace('overlap==4','overlap==3')
 return s,k
def build(d,strong=False):
 s,k=source(strong)
 sp.run(['g++','-std=c++20','-march=native','-O3','-I',str(P),'-x','c++','-','-o',d/'flat'],input=(s+k).encode(),check=True)
def getbanks(d,m,a):
 def gen(n,b):
    return sp.check_output([d/'u',str(n),str(3*n-b//2)],stderr=sp.DEVNULL)
 if m>=6 and a==16:
    u=gen(m,a)
    if not u:return b'',b''
 v=gen(15-m,48-a)
 u=gen(m,a)if v else b''
 return u,v
def sample(d,r,m,a,period):
 t=cpu();u,v=getbanks(d,m,a)
 n=m
 sizes=[z.count(b'\n') for z in (u,v)]
 if len(v)<len(u):u,v,n=v,u,15-m
 inp=b''.join(v.splitlines(True)[::period])
 f=d/'root';f.write_bytes(u)
 y=sp.run([d/'flat',str(m),str(a),str(n),f],input=inp,check=True,capture_output=True)
 trace=list(map(int,y.stderr.split()))
 z=[m,a,n,*sizes,inp.count(b'\n'),*trace]
 r.append(z)
 print(*z,round(cpu()-t,2),flush=True)
if __name__=='__main__':
 t=Path(sys.argv[1]);build(t)
 out=[];step=int(sys.argv[2])
 for m in (4,5,6,7):
    for a in range(16,min(32,6*m)+1,2):sample(t,out,m,a,step)
 print('CPU',cpu())
