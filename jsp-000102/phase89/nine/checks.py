"""Compare actual anchored words with an older physical placement engine."""
from flat89 import *
import placement
def compile(t):
 head=placement.HEAD.replace('inc[7]==7','inc[7]==9').replace('inc+8)<7','inc+8)<9')
 head=head.replace('int weight;', 'int weight,leftsize;')
 sv=flats.source(True)[1].replace('if(overlap==3)inspect(w);',
      'if(overlap==3){rmap=r.data();tmap=t.data();inspect(w);}')
 z=(J/'phase81/five/last.cpp').read_text()
 z=z[z.index('#include <fstream>'):]
 z=z[:z.index('     ++num;')]+'''int arr[15];
     for(int i=0;i<15;i++)arr[i]=w[i]^(x>7?1024:0);
     inspect(arr);'''+z[z.index('  };',z.index('     ++num;')):]
 for name,src in [('old',z),('anch',sv),('tri',(P/'three.inc').read_text())]:
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(P),'-x','c++','-','-o',str(t/name)],input=(head+src).encode(),check=True)
 sp.run(['g++','-std=c++20','-O3','-march=native',J/'phase81/axis/upper.cpp','-o',t/'u'],check=True)
def sample(t,m,a,n):
 q,r=flats.getbanks(t,m,a);left=m
 if m!=3 and len(q)>len(r):q,r,left=r,q,15-m
 lines=r.splitlines(True);r=b''.join(lines[(2*i+1)*len(lines)//(2*n)]for i in range(n))
 f=t/'bank';f.write_bytes(q)
 alt=[t/'tri',str(a)] if m==3 else [t/'anch',str(m),str(a),str(left),f]
 x,y=[sorted(sp.check_output(c,input=r,stderr=sp.DEVNULL).splitlines(True))for c in [[t/'old','0',str(left),f,'9'],alt]]
 assert len(x)>0 and x==y and len(x)==len(set(x))
 print(m,a,n,len(x),flush=True)
 return [m,a,n,sha(q),sha(r),len(x),sha(b''.join(x))]
if __name__=='__main__':
 if not __debug__:raise ValueError()
 s=cpu()
 with tempfile.TemporaryDirectory()as tmp:
    t=Path(tmp);compile(t)
    y=[sample(t,*q)for q in [(3,16,29),(4,18,19),(5,18,19),(6,20,9),(7,26,13)]]
 p=P/'checks.json'
 if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=y,cpu=cpu()-s),indent=1)+'\n')
 else:assert y==json.loads(p.read_text())['checked']
 print('CPU',cpu()-s)
