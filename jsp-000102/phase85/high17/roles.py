from pathlib import Path
import sys,inspect
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase82/high'))
import tighten
from price import *
def make(t):
    co=cc; fix=lambda src,exe:None
    env=dict(vars(tighten));env['cc']=fix
    exec(inspect.getsource(tighten.price.build),env)
    exec(inspect.getsource(tighten.upgrade),env)
    env['build'](t);env['upgrade'](t)
    p=t/'mark.cpp';co(p,t/'mark')
    p=t/'field.cpp';s=p.read_text().replace('defects==55','defects==57');p.write_text(s)
    q=J/'phase84/nine'
    a=(q/'quickfield.py').read_text().split("if __name__")[0].split("def quick(t):")[1]
    a=a.replace('15','17').replace('times[j]==2','times[j]==1||r==5&&times[j]==2')
    a=a.replace("""(HERE/'earlyfield.inc').read_text()""","""(HERE/'earlyfield.inc').read_text().replace('15','17').replace('22-3*r','25-3*r')""")
    a=a[:a.index("    sp.run")]
    env['HERE']=q;exec("def quick(t):"+a,env);env["quick"](t)
    a=(q/'speed.py').read_text().split("if __name__")[0];a=a[a.index('def speed'):]
    exec(a.replace('22-3*r','25-3*r'),env);env['speed'](t)
def batch(t,ws):
    j=cpu()
    raw=''.join(' '.join(map(str,w))+'\n' for _,w in ws).encode()
    p=run([t/'mark'],raw)
    nb,labels=map(int,p.stderr.split());assert nb==len(ws)
    data=p.stdout
    print(len(ws),labels,round(cpu()-j,3),end=' ',flush=True)
    a,data=step(t,6,data);b,tail=step(t,27,data)
    print(a[-2:],b[-2:],round(cpu()-j,3),flush=True)
    return [nb,labels,sha(raw),sha(p.stdout),a,b,tail.decode()]
if __name__=='__main__':
    t=Path('/tmp/high85')
    if not(t/'field').exists():make(t)
    W=json.load(gzip.open(D/'geometry.json.gz'))['words']
    batch(t,W[::int(sys.argv[1])])
