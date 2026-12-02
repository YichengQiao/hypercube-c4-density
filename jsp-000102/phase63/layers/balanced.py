"""Reconstruct every cycle-walk checkpoint from labelled edges and directly verify its reported counts."""
import argparse,json,os,resource,subprocess,tempfile,time
from pathlib import Path
from audit import P,read,test
E=[(x,x+2**d) for x in range(256) for d in range(8) if not x>>d&1]
def run(rounds,steps,record,steep):
    start=time.monotonic();os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    stages={};best={};store={}
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'run';subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(P/'balanced.cpp'),'-o',str(exe)],check=True)
        for j,name in enumerate(('one','cap18','eleven')):
            seed=63001+j;initial=read(name)
            proc=subprocess.run([exe,str(rounds),str(steps),str(seed)]+(['steep'] if steep else []),input=' '.join(str(int(e in initial)) for e in E).encode(),
                                stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
            stages[name]={'log':proc.stderr.decode().splitlines(),'steps':[]}
            for l in proc.stdout.decode().splitlines():
                *s,word=l.split();r,step,z,d,f,ex,nb,sx=map(int,s)
                g={e for e,b in zip(E,word) if b=='1'};data=test(g)
                assert len(word)==1024 and len(g)==683
                assert (z,d,f,nb)==(data['Z'],data['D'],data['full_squares'],data['local_Q6_stars']['failed'])
                assert (ex==0)==all(v['bad']==0 for k,v in data['proper_faces'].items() if k!=2)
                stages[name]['steps'].append([r,step,z,d,f,ex,nb,sx])
                for group in ['caps','all','star']:
                    if f and (z<9 or d<53 or ex):continue
                    if group=='all' and sx:continue
                    key=(nb,sx,f) if group=='star' else (f,)
                    if group not in best or key<((best[group][6],best[group][7],best[group][0]) if group=='star' else (best[group][0],)):
                        best[group]=[f,name,r,step,z,d,nb,sx]
                        store[group]=g
                if f==0:
                    (P/'candidate-683.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(g)));break
    checked=dict(rounds=rounds,steps=steps,stages=stages,best=best)
    label='steep' if steep else 'walk';dest=P/(label+'.json')
    if record:
        for group,g in store.items():
            (P/(label+'-'+group+'.edges')).write_text(''.join(f'{x} {y}\n' for x,y in sorted(g)))
        u=resource.getrusage(resource.RUSAGE_CHILDREN)
        cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),elapsed=round(time.monotonic()-start,3),
                  peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
        dest.write_text(json.dumps(dict(checked=checked,cost=cost),indent=1)+'\n')
    else:
        old=json.loads(dest.read_bytes()) if dest.exists() else {}
        if old and old['checked']['rounds']==rounds and old['checked']['steps']==steps:
            assert old['checked']==checked and all(read(label+'-'+group)==g for group,g in store.items())
    print(best,{name:v['log'][-1] for name,v in stages.items()},round(time.monotonic()-start,3))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rounds',type=int,default=25);p.add_argument('--steps',type=int,default=3000)
    p.add_argument('--record',action='store_true');p.add_argument('--steep',action='store_true');a=p.parse_args();run(a.rounds,a.steps,a.record,a.steep)
