"""Price all coordinate five-dimensional partitions of the d<=4 survivors."""
from count import HERE
from itertools import permutations
from collections import Counter
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,tempfile,sys,time
def veto():
    rows=sum([json.loads((HERE/f).read_bytes())['rows'] for f in ['price10-0-12.json','price10-12-179.json']],[])
    assert len(rows)==len({m for m,_,_,_ in rows})==179
    selected=[m for m,s,k,v in rows if v[0]=='NONE'];assert all(k==107 and v[0] in ('YES','NONE') for m,s,k,v in rows)
    images=set()
    for p in permutations(range(5)):
        perm=[sum(1<<p[i] for i in range(5) if x>>i&1) for x in range(32)]
        for m in selected:images.add(sum(1<<perm[x] for x in range(32) if m>>x&1))
    return selected,images
def run(record,integer=False):
    start=time.monotonic();tick=time.process_time();t=json.loads((HERE/'count.json').read_bytes())['checked']['classes']
    pool=json.loads(gzip.decompress((HERE/'front.json.gz').read_bytes()));selected,images=veto()
    cap=(HERE.parent/'transfer/caps.txt').read_bytes()
    assert hashlib.sha256(cap).hexdigest()=='b6429abc60ae9e8d72cae126a2191ed8436fa2e4add2ce7015ccf70a4f0f888b'
    lines=[cap.decode(),str(len(images)),' '.join(map(str,sorted(images)))]
    for i,r in enumerate(t):
        group=[a for a in pool if a[0]==i]
        lines.extend([str(i),' '.join(map(str,r['physical_axes'])),str(len(group))])
        lines+=['%d %d'%(int(w,16),m) for idx,w,m in group]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'screen'
        opts=['-DPHYSICAL_DIRECTION_INTEGERS'] if integer else []
        cpuinfo=Path('/proc/cpuinfo');features=cpuinfo.read_text().split() if cpuinfo.exists() else []
        opts+=['-m'+flag for flag in ('popcnt','bmi2') if flag in features]
        subprocess.run(['g++','-O3','-std=c++20',*opts,str(HERE/'five.cpp'),'-o',exe],check=True)
        run=subprocess.run([exe],input=('\n'.join(lines)+'\n').encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    groups=[[0]*4 for _ in t];results=[];reject=[]
    for ref,row in zip(pool,run.stdout.splitlines(),strict=True):
        i,w,m,b,a,base,price=map(int,row.split());assert ref==[i,hex(w),m] and a<=b and (price>=425)==bool(a) and (base>=425)==bool(b)
        for j,ok in enumerate((b,a)):
            if ok:groups[i][2*j]+=1;groups[i][2*j+1]+=m*t[i]['spaces']
        if a:results.append(ref)
        elif len(reject)<30 or b:reject.append([*ref,base,price])
    payload=json.dumps(results,separators=(',',':')).encode()
    facts=dict(forbidden_local_orbits=len(selected),groups=groups,totals=list(map(sum,zip(*groups))),
               pricing=run.stderr.decode().strip(),sample_exclusions=reject,remaining_sha256=hashlib.sha256(payload).hexdigest())
    prefix='integer' if integer else 'five'
    dest=HERE/(prefix+'.json');cache=HERE/(prefix+'.json.gz');u=resource.getrusage(resource.RUSAGE_CHILDREN)
    perf=dict(cpu=round(time.process_time()-tick+u.ru_utime+u.ru_stime,3),elapsed=round(time.monotonic()-start,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:
        dest.write_text(json.dumps(dict(checked=facts,cost=perf),indent=1)+'\n');cache.write_bytes(gzip.compress(payload,mtime=0))
    else:assert json.loads(dest.read_bytes())['checked']==facts and gzip.decompress(cache.read_bytes())==payload
    print(facts['totals'],facts['pricing'],perf)
if __name__=='__main__':run('--record' in sys.argv,'--integer' in sys.argv)
