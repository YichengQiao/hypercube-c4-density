from pathlib import Path
import subprocess,time,resource,sys,shutil,tempfile,json,hashlib
N=Path(__file__).resolve().parent;J=N.parents[1];W=J/'phase74/walk'
srcs=[W/'A682.edges',W/'D682.edges',W/'nonodd.edges',J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges']
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def stats(f):
    E=set();q=[0]*8
    for row in f.read_text().splitlines():
       x,y=map(int,row.split())
       assert 0<=x<y<256 and (x^y).bit_count()==1 and (x,y)not in E
       E.add((x,y));q[(x^y).bit_length()-1]+=1
    u=[0]*5
    for x in range(256):
       for i in range(8):
          for j in range(i):
             a,b=1<<i,1<<j
             if not x&(a|b):
                u[sum(edge in E for edge in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)])]+=1
    assert sum(u)==1792 and not u[4]
    return dict(sha=hashlib.sha256(f.read_text().encode()).hexdigest(),n=len(E),cols=q,squares=u)
def code():
    return ((N/'local.cpp').read_text().split('void run(Bank')[0]+
        (W/'independent.cpp').read_text().split('void check(')[0]+
        (N/'join.cpp').read_text())
def run(n,cap):
    t=cpu()
    data=''.join('682\n'+p.read_text().strip()+'\n'for p in srcs[:n]).encode()
    checks=[stats(f) for f in srcs[:n]]
    assert len(checks)==n and all(v['n']==682 for v in checks)
    with tempfile.TemporaryDirectory()as d:
       e=Path(d)/'exe';f=Path(d)/'sol'
       subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',e],input=code().encode(),check=True)
       try:r=subprocess.run([e,str(n),f],input=data,stdout=subprocess.PIPE,check=True,timeout=cap)
       except subprocess.TimeoutExpired as err:
           print('timeout',err.stdout.decode()[-200:]);raise
       s=stats(f);win=s['n']>=683
       rows=r.stdout.decode().splitlines()
       assert win or int(rows[-1].split()[2])==(16*n+1)*(16*n)//2*645120
       ck=dict(checks=checks,log=rows,graph=s)
       name='win'if win else 'n'+str(n)
       dest=N/(name+'.json');raw=N/(name+'.edges')
       obj=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
       if win or '--record'in sys.argv:
           dest.write_text(json.dumps(obj,indent=1)+'\n');shutil.copyfile(f,raw)
       assert json.loads(dest.read_text())['checked']==ck and stats(raw)==s
       print(s,rows[-1],[z for z in rows if z.startswith('record')],obj['cpu_s'],obj['peak_kib'])
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
