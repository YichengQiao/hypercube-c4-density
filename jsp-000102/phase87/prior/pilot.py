"""Sparse deterministic sample of penultimate prefixes. Not a probability sample."""
from roll import *
def pilot(t):
    st=geo.cpu()
    s=(J/'phase81/axis/upper.cpp').read_text()
    s=s.replace('for(auto&s:layer){\n   int used','int r=-1;for(auto&s:layer){\n   if(i==10 && (++r)%1024)continue;\n   int used')
    assert '1024' in s
    (t/'pilot.cpp').write_text(s)
    sp.run(['g++','-march=native','-std=c++20','-O3','-I',P,t/'pilot.cpp','-o',t/'pilot'],check=True)
    p=sp.run([t/'pilot','10','13'],capture_output=True,check=True)
    q=sp.run([t/'g','5','18','0'],input=p.stdout,capture_output=True,check=True)
    print(p.stderr.decode(),q.stderr.decode(),geo.cpu()-st,flush=True)
    data=q.stdout.splitlines(True)
    out=[p.stderr.decode(),digest(p.stdout),q.stderr.decode(),digest(q.stdout)]
    sub=data[::max(1,len(data)//8192)]
    part=body(t,sub,0);out.append(part)
    print(part[:2],part[2][:3],geo.cpu()-st)
    f=HERE/'pilot.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st),indent=1))
    else:assert out==json.loads(f.read_bytes())['checked']
if __name__=='__main__':pilot(Path(sys.argv[1]).resolve())
