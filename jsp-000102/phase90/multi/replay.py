from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp,sys,resource,json,time,os
D=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError()
def call(k,*a):
    sp.run([sys.executable,'-B',str(D/(k+'.py')),*map(str,a)],check=True)
s=time.monotonic()
with TemporaryDirectory()as t:
    call('geo',t,3,3)
    for z in (2,3):
        for n in range(2,7):
            if (z,n)not in ((3,3),(2,6)):call('geo',t,z,n,'--reuse')
    call('fast',t,6)
    for k in ('solve','density','audit'):call(k,t,'large')
    call('check')
r=resource.getrusage(resource.RUSAGE_CHILDREN)
obj=dict(all_agree=True,cpu_s=r.ru_utime+r.ru_stime,wall_s=time.monotonic()-s,peak_kib=r.ru_maxrss)
if '--record'in sys.argv:(D/'cold.json').write_text(json.dumps(obj,indent=1)+'\n')
print(obj)
