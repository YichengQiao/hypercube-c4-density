"""All fixed alignments on the second seed; all isometries on the pre-budgeted bins."""
from replay import winner
from physical import *
import json,resource,subprocess,tempfile,sys,time

def main(record):
    start=time.monotonic();c0=time.process_time();book=[];best=None
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        for name in ('defect','relative'):
            subprocess.run(['g++','-std=c++20','-O3','-march=native',P/(name+'.cpp'),'-o',t/name],check=True)
        for axis in range(8):
            raw=''.join(' '.join(map(str,as_bank(g)))+'\n' for g in shores(read('mixed.edges'),axis)).encode()
            data=t/'banks'
            with data.open('wb') as f:subprocess.run([t/'defect','4','1','0','dump'],input=raw,stdout=f,check=True)
            with data.open('rb') as f:
                counts=[]
                while True:
                    offset=f.tell();line=f.readline()
                    if line.startswith(b'X'):break
                    counts.append(line.decode().strip())
            totals={int(s.split()[1]):int(s.split()[2]) for s in counts if s.startswith('T ')}
            # Set before the matching scan. Only three (> 1 billion) bins exceed this budget.
            allow=sorted(n for n,c in totals.items() if c<=1_000_000_000)
            with data.open('rb',buffering=0) as f:
                f.seek(offset)
                output=subprocess.run([t/'relative','edit',','+','.join(map(str,allow))+','],stdin=f,check=True,
                                      capture_output=True).stdout.decode().splitlines() if allow else []
            all_rows=[list(map(int,s.split()[1:])) for s in output]
            needed=[set(),set()];params=[{},{}]
            for n,delta,count,m,ties,i,j,pi,tr,h,rev in all_rows:
                needed[rev].add(i);needed[1-rev].add(j)
            with data.open('rb') as f:
                f.seek(offset)
                for a in range(2):
                    head,n=f.readline().split();assert head==b'X'
                    for i in range(int(n)):
                        row=f.readline()
                        if i in needed[a]:params[a][i]=list(map(int,row.split(None,3)[:3]))
                direct=[list(map(int,s.split()[1:])) for s in f]
            rows=[]
            for n,delta,count,m,ties,i,j,pi,tr,h,rev in all_rows:
                rows.append(dict(left_edges=n,changed_edges=delta,positions=count,matching=m,ties=ties,
                                 switches=[params[rev][i],params[1-rev][j]],pi=pi,translation=tr,heavy=h,reversed=rev))
            assert sum(r['positions'] for r in rows)==sum(totals[n] for n in allow)
            direct_rows=[]
            for n,delta,count,m,ties,wa,ka,fa,wb,kb,fb,h in direct:
                direct_rows.append(dict(left_edges=n,changed_edges=delta,positions=count,matching=m,ties=ties,
                     switches=[[wa,ka,fa],[wb,kb,fb]],pi=0,translation=0,heavy=h,reversed=0))
            for r in rows+direct_rows:
                g,info=winner('mixed',axis,'extended',r);r['physical']=info
                if best is None or len(g)>len(best):best=g
            book.append(dict(axis=axis,counts=counts,all_relative=allow,frontier=rows,direct=direct_rows))
    result=dict(seed=digest('mixed.edges'),charts=book)
    cost=resource.getrusage(resource.RUSAGE_CHILDREN)
    costs=dict(cpu_seconds=round(time.process_time()-c0+cost.ru_utime+cost.ru_stime,3),wall_seconds=round(time.monotonic()-start,3),
        peak_kib=max(cost.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:write('mixed-extended-best.edges',best)
    assert best==read('mixed-extended-best.edges');result['best_sha256']=digest('mixed-extended-best.edges')
    f=P/'mixed-extended.json'
    if record:f.write_text(json.dumps(dict(checked=result,cost=costs),indent=1)+'\n')
    else:assert result==json.loads(f.read_bytes())['checked']
    print(costs,len(best), [(q['axis'],sum(r['positions'] for r in q['frontier']),min([65]+[r['matching'] for r in q['direct']+q['frontier']])) for q in book])

if __name__=='__main__':main('--record' in sys.argv)
