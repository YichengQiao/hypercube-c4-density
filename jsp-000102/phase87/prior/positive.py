"""Discard a zero-loss edit in the word or any tied single-star word."""
from rapid import *
def compilepos(t):
    s=(t/'g.cpp').read_text()
    l='  int sub[4]'
    assert l in s
    s=s.replace(l,'''  for(int e:w)if(hit[e]==7)return;
  for(int x:sites)if(pc(st[x])==4 && (bad[x]&~st[x]))return;
  int sub[4]''')
    (t/'pos.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,t/'pos.cpp','-o',t/'pos'],check=True)
def estimate(t):
    from roll import body
    st=geo.cpu();compilepos(t)
    p=sp.run([t/'pilot','10','13'],capture_output=True,check=True)
    q=sp.run([t/'pos','5','18','0'],input=p.stdout,capture_output=True,check=True)
    print(p.stderr.decode(),q.stderr.decode(),geo.cpu()-st,flush=True)
    data=q.stdout.splitlines(True)
    out=[p.stderr.decode(),digest(p.stdout),q.stderr.decode(),digest(q.stdout)]
    dt=geo.cpu()
    part=body(t,data,0);out.append(part)
    elapsed=geo.cpu()-dt
    print(part[:2],part[2][:3],elapsed)
    f=HERE/'estimate.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st,worker=elapsed),indent=1))
    else:assert out==json.loads(f.read_bytes())['checked']
if __name__=='__main__':estimate(Path(sys.argv[1]).resolve())
