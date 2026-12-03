"""Read-only check of the light-triple star calculation."""
from pathlib import Path
import hashlib,json,resource,subprocess,tempfile,time
if not __debug__:raise RuntimeError("requires enabled assertions")
S=Path(__file__).resolve().with_suffix(".cpp")
start=time.process_time()
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/'run'
    subprocess.run(['g++','-O3','-march=native','-std=c++20',str(S),'-o',str(f)],check=True)
    rows=[list(map(int,line.split())) for line in subprocess.check_output([f]).splitlines()]
assert [row[:3]for row in rows]==[[u,v,t]for u,v in ((1,2),(1,3),(3,3))for t in range(4)]
assert [row[3]for row in rows]==[13308,75439,332,0,4589,32772,63,0,1695,10570,49,0]
assert [row[4]for row in rows]==[0,4]+[0]*10 and not any(row[5]for row in rows)
a=resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(source_normalized_sha256=hashlib.sha256(S.read_text().encode()).hexdigest(),
 columns="u,v,t,candidates,base,all",rows=rows,cpu_s=a.ru_utime+a.ru_stime+time.process_time()-start,
 peak_process_kib=max(a.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))))
