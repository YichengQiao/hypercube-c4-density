from pathlib import Path
import importlib.util,sys,json
D=Path(__file__).resolve().parent;J=D.parents[1]
spec=importlib.util.spec_from_file_location('arms83',J/'phase83/arms/geo.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
sp=g.sp;cpu=g.cpu
def make(t):
    s=(J/'phase83/arms/geo.py').read_text().split('def build(t):')[1].split("    (t/'g.cpp')")[0]
    env={'J':J};exec('if True:'+s,env)
    s=env['s'].replace('==55','==57').replace('55-dir','57-dir').replace(',55>',',57>').replace(',110)',',114)').replace('dir[7]==5','dir[7]==7').replace('       if(h<3','''       if(delta==0)for(int i=0;i<=h;i++){
             if(bad[sub[i]]&~mask[i])return false;
         }
         if(h<3''')
    s+=(J/'phase83/pair/join.cpp').read_text().split('void finish(')[0]
    (t/'v.cpp').write_text(s+(D/'join.cpp').read_text())
    g.cc(t/'v.cpp',t/'go')
    g.cc(J/'phase81/axis/upper.cpp',t/'upper')
def rows(z,n):
    m=15-z-n
    for b in range(18,(25 if n==m else 33),2):yield m,b
def run(t,z,n,pilot=False):
    s=cpu();t.mkdir(exist_ok=True,parents=True)
    if '--reuse' not in sys.argv:make(t)
    data={}
    for m,b in rows(z,n):
        t0=cpu()
        k=f'b{m}-{b}'
        if not(t/k).exists():
            raw=sp.check_output([t/'upper',str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            (t/k).write_bytes(raw)
        raw=(t/k).read_bytes()
        stem=f'w{z}_{n}_{b}'
        r=sp.run([t/'go',str(z),str(m),str(50-b)]+(['pilot']if pilot else []),check=True,capture_output=True,input=raw)
        q=list(map(int,r.stderr.split()));assert q[-1]==r.stdout.count(b'\n')
        print(stem,len(raw.splitlines()),q,cpu()-t0,flush=True)
        data[stem]=[[len(raw.splitlines()),*q],g.sha(raw),g.sha(r.stdout)]
        if not pilot:(t/stem).write_bytes(r.stdout)
    f=D/('pilot'if pilot else 'geo');f=D/(f.name+f'{z}{n}.json')
    rep=dict(checked=data,cpu=cpu()-s)
    if '--record' in sys.argv:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==data
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve(),int(sys.argv[2]),int(sys.argv[3]),'--pilot'in sys.argv)
