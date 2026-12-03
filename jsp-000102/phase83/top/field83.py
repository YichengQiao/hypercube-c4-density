from pilot import *
import hashlib,resource,time
J=P.parents[1]
sys.path.insert(0,str(J/'phase80/connected'))
import field
def build_field(t):
    src=field.src
    assert "defects==53" in src
    src=src.replace('defects==53','defects==55')
    for name,code in [('field',src),('mark',(J/'phase80/connected/mark.cpp').read_text())]:
        (t/(name+'.cpp')).write_text(code)
        sp.run(['g++','-march=native','-I',str(P),'-std=c++20','-O3',t/(name+'.cpp'),'-o',t/name],check=True)
def hash(x):return hashlib.sha256(x).hexdigest()
def step(t,ws):
    st=time.monotonic()
    b=''.join(' '.join(map(str,w))+'\n'for _,w in ws).encode()
    assert all(len(w)==len(set(w))==15 for _,w in ws)
    p=sp.run([t/'mark'],capture_output=True,input=b,check=True)
    num,n=map(int,p.stderr.split());a=p.stdout
    assert len(ws)==num
    ans=[num,n,hash(b),hash(a)]
    for d in (20,55):
        if not a:break
        r=sp.check_output([t/'field','1',str(d)],input=a)
        nodes=0;left=[]
        for line,res in zip(a.splitlines(),r.splitlines(),strict=True):
            w=line.split();v=res.split()
            assert w[:2]==v[:2]and len(w)==17+int(w[1]) and set(v[3:])<=set(w[17:])
            nodes+=int(v[2])
            if len(v)>3:left.append(b' '.join([w[0],str(len(v)-3).encode(),*w[2:17],*v[3:]])+b'\n')
        ans.append([d,hash(r),nodes,len(left)])
        a=b''.join(left)
    print(num,n,nodes if n else 0,len(a),round(time.monotonic()-st,1),flush=True)
    return [ans,a.decode()]
if __name__=='__main__':
    t=Path('/tmp/el83')
    if not(t/'field').exists():build_field(t)
    data=json.loads(gzip.decompress((t/'all.gz').read_bytes()))
    print(step(t,data[::400])[0])
