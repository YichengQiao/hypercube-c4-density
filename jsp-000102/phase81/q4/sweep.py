"""Run one disjoint stride of the (38,39,41,42,43,43) chamber sweep."""
from pathlib import Path
import sys,json,resource,subprocess,time,hashlib,struct,shutil,gzip
from build import here, D, build
J=D.parents[1]
q=[41,42,43,43,38,39]
def sha(p):
    with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def res():
    x=[resource.getrusage(q)for q in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)]
    return sum(v.ru_utime+v.ru_stime for v in x), max(v.ru_maxrss for v in x)
def gen(t,d,b,i):
    with (b/'data').open('rb')as f,(t/'near.log').open('wb')as e:
        subprocess.run(['/usr/bin/time','-v','-o',t/'time',d/'fast',b/'single','16','16',t/'n',str(i)],stdin=f,stderr=e,check=True)
def far(t,d,b,prog,kernel):
    rows=t/'n4'
    phys=list(map(int,subprocess.check_output([b/'physical',rows,*map(str,q)]).split()))
    assert 56*phys[0]==rows.stat().st_size
    start=time.monotonic()
    with (t/'far').open('wb')as o,(t/'far.log').open('wb')as log:
        with subprocess.Popen([prog,b/'bank','1024',kernel],stdin=subprocess.PIPE,stdout=o,stderr=log)as proc:
            with rows.open('rb')as f,proc.stdin as pipe:
                pipe.write(b'44 43 42 42 47 46\n')
                shutil.copyfileobj(f,pipe)
            assert proc.wait()==0
    elapsed=time.monotonic()-start
    n,*allv=map(int,subprocess.check_output([d/'stats',t/'far',t/'sem']).split())
    assert len(allv)==10 and n==phys[0]
    log=(t/'far.log').read_text().splitlines()
    assert log[0]=='bank 2 8192' and int(log[-1].split()[0])==n
    tickets=[]
    with rows.open('rb')as f:
        for x,y in zip(log[1:-1:2],log[2:-1:2],strict=True):
            assert x.startswith('OPEN ')and y.startswith('ROW ')
            i=int(y[4:]); f.seek(56*i)
            tickets.append([i,list(struct.unpack('<Q12I',f.read(56))),list(map(int,x.split()[1:]))])
    assert len(tickets)==allv[-1]
    return dict(physical=phys,sem_sha=sha(t/'sem'),totals=[v for i,v in enumerate(allv)if i not in (1,4)],
                tickets=sorted(tickets)),dict(matcher_wall_s=elapsed,prefilter=[allv[1],allv[4]])
def measure(path):
    row={k:v for k,v in [line.strip().split(': ',1)for line in path.read_text().splitlines() if ': 'in line]}
    assert int(row['Exit status'])==0
    w=row['Elapsed (wall clock) time (h:mm:ss or m:ss)'].split(':')
    return dict(cpu_s=sum(float(row[k+' time (seconds)'])for k in ('User','System')),
                wall_s=sum(float(t)*60**i for i,t in enumerate(reversed(w))),peak_kib=int(row['Maximum resident set size (kbytes)']))
def run(t,d,b,i,prog,kernel,record=False):
    if not __debug__:raise ValueError('Enable assertions')
    if not (t/'near.log').exists():gen(t,d,b,i)
    name=here/f'r{i:02}.json.gz'
    nt=measure(t/'time')
    t0=res()[0];w=time.monotonic()
    z,tm=far(t,d,b,prog,kernel)
    z.update(near=(t/'near.log').read_text().strip(),near_sha=sha(t/'n4'),id=i)
    assert int(z['near'].splitlines()[-1].split()[3])==z['physical'][0]
    tm.update(cpu_s=res()[0]-t0,wall_s=time.monotonic()-w,peak_kib=res()[1],matcher=prog.name)
    result=dict(checked=z,near=nt,far=tm)
    if record:
        with name.open('xb')as f:f.write(gzip.compress(json.dumps(result,indent=1).encode(),mtime=0))
    assert json.load(gzip.open(name))['checked']==z
    print(i,nt,tm,z['physical'],z['totals'][-3:],flush=True)
    return result
