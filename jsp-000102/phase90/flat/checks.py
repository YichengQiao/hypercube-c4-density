"""Compare actual anchored words with an older physical placement engine."""
from flat import *
init()
import placement
def compile(t):
 head=placement.HEAD.replace('inc[7]==7','inc[7]==13').replace('inc+8)<7','inc+8)<13')
 head=head.replace('int weight;', 'int weight,leftsize;')
 sv=source()[1].replace('if(hit==1)inspect(w);',
      'if(hit==1){rmap=t.data();tmap=acts[0].data();inspect(w);}')
 z=(J/'phase81/five/last.cpp').read_text()
 z=z[z.index('#include <fstream>'):]
 z=z[:z.index('     ++num;')]+'''int arr[15];
     for(int i=0;i<15;i++)arr[i]=w[i]^(x>7?1024:0);
     inspect(arr);'''+z[z.index('  };',z.index('     ++num;')):]
 z=z.replace('for(int f:b)if(f>e)for(const auto* p:index[inv[f]]){','for(auto&old:rooted){const auto*p=&old;int f=-1;')
 for name,src in [('old',z),('anch',sv)]:
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(P),'-x','c++','-','-o',str(t/name)],input=(head+src).encode(),check=True)
 large.build(t)
def twist(line):
 p=(5,1,4,0,6,2,3,7)
 def move(e):
    v,k=divmod(e,8)
    v=93^sum(((v>>i)&1)<<p[i]for i in range(8))
    return 8*(v&~(1<<p[k]))+p[k]
 return sorted(move(int(e))for e in line.split())
def sample(t,m,a,n):
 q,r=flats.getbanks(t,m,a);left=m
 if len(q)>len(r):q,r,left=r,q,15-m
 lines=r.splitlines(True);r=b''.join(lines[(2*i+1)*len(lines)//(2*n)]for i in range(n))
 f=t/'bank';f.write_bytes(q)
 alt=[t/'anch',str(m),str(a),str(left),f]
 x,y=[sorted(sp.check_output(c,input=r,stderr=sp.DEVNULL).splitlines(True))for c in [[t/'old','0',str(left),f,'13'],alt]]
 assert x==y and len(x)==len(set(x)),(len(x),len(y),len(set(x)),len(set(y)))
 assert x
 rr=''.join(' '.join(map(str,twist(line)[::-1]))+'\n'for line in r.splitlines()).encode()
 z=sorted(sp.check_output(alt,input=rr,stderr=sp.DEVNULL).splitlines(True))
 target=sorted((' '.join(map(str,twist(line)))+' \n').encode()for line in x)
 assert z==target
 print(m,a,n,len(x),flush=True)
 return [m,a,n,sha(q),sha(r),len(x),sha(b''.join(x)),sha(b''.join(z))]
if __name__=='__main__':
 if not __debug__:raise ValueError()
 s=cpu()
 with tempfile.TemporaryDirectory()as tmp:
    t=Path(sys.argv[sys.argv.index('--dir')+1]if '--dir'in sys.argv else tmp);compile(t)
    y=[sample(t,*q)for q in [(1,6,301),(2,10,100),(3,14,47),(4,16,16),(5,16,7),(6,18,7),(7,20,6)]]
 p=T/'checks.json'
 if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=y,cpu=cpu()-s),indent=1)+'\n')
 else:assert y==json.loads(p.read_text())['checked']
 print('CPU',cpu()-s)
