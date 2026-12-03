"""Independent 105 + 112 subcase within the 248-edge branch."""
from data import *
import hashlib,subprocess,sys,tempfile,time,resource
D=Path(__file__).resolve().parent
A=J/'phase70/deg'
sys.path.insert(0,str(A))
from make import data
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def sha(b):return hashlib.sha256(b).hexdigest()
def words(items):return ''.join(' '.join(map(str,r))+'\n'for r in items)
def run(td):
    timers=[]
    st=cpu()
    high=data()
    def step():
        nonlocal st
        timers.append(round(cpu()-st,3));st=cpu()
    p=Path(td)
    (p/'common.h').write_text((A/'extend.cpp').read_text().split('void pairup()')[0])
    progs=['both','seeds','fill','other','rows']
    for name in progs:
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-I',p,D/(name+'.cpp'),'-o',p/name],check=True)
    step()
    def launch(n,stdin,*args):
        out=subprocess.check_output([p/n,*args],input=stdin,text=True,timeout=90)
        step()
        return out
    graphs=list(near())
    assert len(graphs)==74
    assert {tuple(sorted(sum(y-x==1<<i for x,y in E)for i in range(6)))for E in graphs} == {
        (40,40,40,40,44,44),(40,40,40,42,42,44),(40,40,42,42,42,42)}
    (p/'near').write_text(words(e for g in graphs for e in g))
    (p/'56').write_text(words(w56()))
    both=launch('both',high).splitlines()
    assert [x for x in both if x.startswith('low')]==['low 51 14 9963 386664 0','low 52 752 4900 34187972 0']
    r=launch('seeds',high);s=launch('fill',r)
    assert r.count('\n')==118 and s.count('\n')==2585
    (p/'roots').write_text(r);(p/'mates').write_text(s)
    output=launch('other',high,p/'roots',p/'mates',p/'56').splitlines()
    triples=''.join(k[4:]+'\n' for k in output if k.startswith('rec '))
    assert triples.count('\n')==5739
    end=launch('rows',triples,p/'near').strip().splitlines()
    assert end[-1]=='374464144 368 0 0 0'
    src=list(sorted(D.glob('*.cpp')))+[D/n for n in ('match.h','replay.py','data.py')]
    src+= [A/'make.py',A/'extend.cpp']+[J/n for n in ('phase69/near248/classes.json.gz',
      'phase69/near248/catalogue.json.gz','phase64/census/atlas131.json.gz',
      'phase64/census/atlas132.json.gz','phase63/nextfaces/high-five.json')]
    return dict(both=both,summary=[k for k in output if not k.startswith('rec ')],
                 intermediate_hashes=[sha(v.encode()) for v in (r,s,triples)],terminal=end,
                 files={v.relative_to(J).as_posix():sha(v.read_bytes())for v in src}),timers

if __name__=='__main__':
    st=cpu();w=time.monotonic()
    with tempfile.TemporaryDirectory()as td:res,tt=run(td)
    log=dict(checked=res,times=tt,cpu_s=round(cpu()-st,3),wall_s=round(time.monotonic()-w,3),
             max_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/'receipt.json'
    if '--record'in sys.argv:f.write_text(json.dumps(log,indent=2)+'\n')
    else:assert res==json.loads(f.read_bytes())['checked']
    print(res['terminal'],tt,log['cpu_s'],log['wall_s'],log['max_child_kib'])
