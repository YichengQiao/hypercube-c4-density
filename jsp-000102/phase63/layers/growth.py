"""Rebuild bounded physical fronts using all 224 independently evaluated star tests."""
import json,resource,subprocess,sys,tempfile,time
from pathlib import Path
from audit import P,read,test
edges=[(x,x|1<<d) for x in range(256) for d in range(8) if not x>>d&1]
def run(record):
    start=time.monotonic();cpu=time.process_time();best=(-1,-999);rows=[]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'trial';subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(P/'grow.cpp'),'-o',str(exe)],check=True)
        for name,seed in [('one',63010),('cap18',63011)]:
            g=read(name);v=' '.join(str(int(e in g)) for e in edges)
            r=subprocess.run([exe,str(seed),'10000'],input=v.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
            *tags,bits=r.stdout.splitlines()[-1].split();trial,n,z,d,f=map(int,tags)
            graph={e for e,b in zip(edges,bits) if b==49};audit=test(graph,False)
            assert len(bits)==1024 and (len(graph),audit['Z'],audit['D'],audit['full_squares'])==(n,z,d,f)
            assert d>=53 and z>=9 and not audit['local_Q6_stars']['failed'] and all(not a['bad'] for k,a in audit['proper_faces'].items() if k!=2)
            rows.append([name,seed,trial,n,z,d,f,r.stderr.decode().splitlines()[-1]])
            if (n,-f)>best:best=(n,-f);winner=graph
    dest=P/'growth.json'
    if record:
        u=resource.getrusage(resource.RUSAGE_CHILDREN)
        dest.write_text(json.dumps(dict(checked=rows,cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,3),
                                 elapsed=round(time.monotonic()-start,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
        (P/'growth-best.edges').write_text(''.join(f'{x} {y}\n' for x,y in sorted(winner)))
    else:assert rows==json.loads(dest.read_bytes())['checked'] and winner==read('growth-best',None)
    print(rows)
if __name__=='__main__':run('--record' in sys.argv)
