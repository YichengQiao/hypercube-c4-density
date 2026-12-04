"""Read-only attribution replay; --full recalculates the native eliminations."""
from summary import *
import subprocess,tempfile,os
def finish(k):
 out,live=data(k)
 ans=checked(f'repeat{k}.gz')
 lows=Counter()
 for u,p,x,test,n in ans['rows']:lows[u]=max(lows[u],x)
 rows=[[i,j,b,h,x,max(y,lows[h])]for (i,j,b),(h,x,y,n)in live.items() if x+max(y,lows[h])<=43]
 assert rows==ans['live']
 s=checked(f'single{k}.gz')
 assert len(s['modes'])==len(rows)
 idx=Counter()
 for line in s['raw'].splitlines():
    r,c,*w=map(int,line.split())
    i,j,b,h,x,y=rows[r]
    assert x<=c<=43-y and [t.bit_count()for t in w]==sorted(s['modes'][r][2:8])
    idx[r]+=1
 assert set(idx)==set(range(len(rows)))
 need={v[3]for v in rows}
 out.update(repriced=len(rows),placements=sum(idx.values()),groups=len(need))
 for stage in [f'column{k}-',f'more{k}-1-']:
    seen=set();remaining=set();allrows=[]
    for p in sorted(HERE.glob(stage+'*gz')):
       z=checked(p.name);allrows+=z['rows']
       assert len(z['open'])==sum(r[-1]for r in z['rows'])
       for r in z['rows']:
           u=r[0];assert u not in seen;seen.add(u)
           if not r[1]or r[-1]:remaining.add(u)
    assert need==seen
    out[stage.strip('-')]=dict(totals=list(map(sum,zip(*allrows)))[2:],unresolved=len(remaining))
    need=remaining
 assert not need
 if k==8:
    cases=checked('exception8.gz')
    need={r[0]for r in cases['which']}
    assert set(range(len(cases['which'])))=={int(r.split()[0])for r in cases['raw'].splitlines()}
    out['gap3']=[len(need),len(cases['which']),len(cases['raw'].splitlines())]
    for stage in ('anchor','hash','joined'):
        scan=[v for p in sorted(HERE.glob(f'{stage}8-*.gz'))for v in checked(p.name)['rows']]
        tested=set(u[0]for u in scan)
        assert len(tested)==len(scan) and tested<=need
        if stage!='joined':assert tested==need
        assert not any(r[1]and r[2]for r in scan)
        need=need-{v[0]for v in scan if v[1]}
        out[stage]=dict(sum=list(map(sum,zip(*scan)))[1:],unresolved=len(need))
    ordinary=checked('ultra8.json')['rows']
    assert len(ordinary)==len(need) and {v[0]for v in ordinary}==need and all(u[1:3]==[1,0]for u in ordinary)
    rare=read('rare8.json')
    assert {s['group']for s in rare}==need
    todo=set(range(len(rare)))
    for run in ('pair','core','long','heavy','last'):
        for p in sorted(HERE.glob('rare-'+run+'*.json')):
            for r in checked(p.name)['rows']:
                assert r[0]in todo
                if r[1]:
                    assert not r[2]
                    todo.remove(r[0])
    assert not todo
    out['rare']=dict(count=len(rare),unresolved=sorted(todo))
 return out
def steps(k,d):
 bank=d/'101bank'
 def job(name,*args):return [str(HERE/name)+'.py',*map(str,args)]
 for script in ('prices','dual','zero'):yield job(script,k)
 for branch in ('small','large'):
    yield job('exact',k,branch)
    yield job('low',k,branch,bank)
 for script in ('list100','strip','stripcheck','list103'):yield job(script,k)
 if k==9:
    yield job('finish',k,bank)
    yield job('join',k);yield job('rect',k)
 else:
    for branch in ('small','large'):yield job('pair8',branch,bank)
 for script in ('estimate','deep','active'):yield job(script,k)
 yield job('bound',k,0,2078 if k==9 else 3315)
 extra=[]if k==9 else ['--eight']
 for script in ('repeat','singles'):yield job(script,*extra)
 yield job('column',0,410 if k==9 else 9999,*extra)
 yield job('more',1,0,25 if k==9 else 53,*extra)
 if k==8:
    yield job('exception')
    for stage in ('anchor','hash','joined'):
       if stage=='joined':yield job('reprice')
       for p in sorted(HERE.glob(f'{stage}8-*.gz')):
          _,a,b=p.stem.split('-')
          yield job('anchor',a,b,'--'+stage)
    for name in ('ultra','rare','dualrare'):yield job(name)
    for run,method in [('pair','pairrare'),('core','core'),('long','long'),('heavy','heavy'),('last','last')]:
       for f in sorted(HERE.glob('rare-'+run+'*.json')):
          yield job(method,f.stem[len('rare-'+run):])
def run():
 assert __debug__
 picks=[int(a)for a in sys.argv if a in ['8','9']]or [8,9]
 if '--full' in sys.argv or '--list' in sys.argv:
    with tempfile.TemporaryDirectory()as tmp:
       d=Path(tmp)
       jobs=[[str(ROOT/'phase83/loose/prisms.py'),tmp,'101','--bank'],[str(HERE/'control.py')]]
       jobs.extend(cmd for k in picks for cmd in steps(k,d))
       for job in jobs:
          print(Path(job[0]).name,*job[1:],flush=True)
          if '--list' not in sys.argv:
             subprocess.run([sys.executable,'-B',*job],cwd=HERE,check=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','PYTHONOPTIMIZE':''})
 for k in picks:
    r=finish(k)
    out=HERE/f'summary{k}.json'
    if '--record'in sys.argv:out.write_text(json.dumps(r,indent=2)+'\n')
    else:assert json.loads(out.read_text())==r
    print(k,r,flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions required')
 run()
