"""Independently reconstruct the flat word and all parities on transfer."""
from eleven import *
init()
import eleven
def source():
 a,b=eleven.source()
 a=a.replace('void inspect(', (P/'validate.inc').read_text().replace("length==9","length==11")+'\nvoid inspect(')
 for args,x in [('sizes[h],misses[h]','-1'),('newsize,m','x')]:
    s=f'if(early(h,{args}))return;'
    assert s in a
    a=a.replace(s,f'if(early(h,{args})){{testcopy(w,i,h,{x},leftsize,weight,{args});return;}}')
 b=b.replace('cerr<<left.size()', 'cerr<<copies<<" "<<switched<<" "<<left.size()')
 return (a+b).encode()
def test(d,m,a):
 u,v=flats.getbanks(d,m,a);n=m
 if len(v)<len(u):u,v,n=v,u,15-m
 lines=v.splitlines(True)
 N=13
 inp=b''.join(lines[(2*i+1)*len(lines)//(2*N)]for i in range(N))
 z=d/'bank';z.write_bytes(u)
 q=sp.run([d/'validate',str(m),str(a),str(n),z],input=inp,capture_output=True,check=True)
 trace=list(map(int,q.stderr.split()))
 print(m,a,trace,flush=True)
 return [m,a,*trace,sha(q.stdout)]
if __name__=='__main__':
 if not __debug__:raise ValueError()
 start=cpu()
 with tempfile.TemporaryDirectory()as f:
    d=Path(f)
    sp.run(['g++','-std=c++20','-march=native','-O3',J/'phase81/axis/upper.cpp','-o',d/'extra'],check=True)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',str(P),'-x','c++','-','-o',d/'validate'],input=source(),check=True)
    z=[test(d,m,a)for m,a in [(3,16),(4,16),(5,18),(6,18),(7,24)]]
 assert sum(t[2]for t in z)>0 and sum(t[3]for t in z)>0
 p=T/'validate.json'
 if '--record'in sys.argv:p.write_text(json.dumps(dict(checked=z,cpu=cpu()-start),indent=2)+'\n')
 else:assert z==json.loads(p.read_text())['checked']
 print('CPU',cpu()-start)
