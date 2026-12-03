from pathlib import Path
import json,gzip,time,tempfile,subprocess,sys,resource
from collections import Counter
D=Path(__file__).resolve().parent;J=D.parents[1]
def pools():
    front=json.loads(gzip.decompress((J/'phase64/census/remaining.json.gz').read_bytes()))
    groups=json.loads((J/'phase63/rank2/count.json').read_bytes())['checked']['classes']
    for i,q,mult in front:
        q=int(q,16) if isinstance(q,str) else q
        group=groups[i];V=group['space']
        reps=sorted({min(v^h for h in V) for v in range(128)})
        active={v^h for j,v in enumerate(reps) if q>>j&1 for h in V}
        assert len(active)==40
        yield i,q,mult*group['spaces'],[int(x in active) for x in range(128)]
def main(record):
    st=time.process_time();t=time.monotonic()
    rows=list(pools());text=''.join(' '.join(map(str,[i,w,*holes]))+'\n' for i,w,n,holes in rows)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'star'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'star.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe],input=text,text=True)
    flags=[];h1=Counter();h2=Counter();old=xs=0
    for (i,w,n,_),line in zip(rows,raw.splitlines(),strict=True):
        a,b,v,axes,u,normal=map(int,line.split());assert (a,b)==(i,w)
        h1[v]+=1;h2[u]+=1;old+=n
        if v<0 or u<0:flags.append([i,w,n,v,axes,u,normal]);xs+=n
    assert len(rows)==3043 and old==447413120
    checked=dict(start=len(rows),removed=len(flags),labelled=xs,rows=flags,star=sorted(map(list,h1.items())),characters=sorted(map(list,h2.items())))
    ch=resource.getrusage(resource.RUSAGE_CHILDREN);cost=dict(cpu_s=round(time.process_time()-st+ch.ru_stime+ch.ru_utime,3),wall_s=round(time.monotonic()-t,3),maxrss_kib=max(ch.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=D/'front.json'
    if record:f.write_text(json.dumps(dict(checked=checked,cost=cost),separators=(',',':'))+'\n')
    else:assert checked==json.loads(f.read_bytes())['checked']
    print(len(flags),xs,h1,h2,cost)
if __name__=='__main__':main('--record' in sys.argv)
