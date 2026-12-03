import subprocess,sys,tempfile,resource,time,json,os
from pathlib import Path
import local,check
from math import comb
from itertools import product
D=check.D
def main():
    t=time.process_time();vals=local.tables()
    with tempfile.TemporaryDirectory() as loc:
        exe=Path(loc)/'five'
        subprocess.run(['g++','-std=c++20','-O3','-mbmi2',str(D/'five.cpp'),'-o',str(exe)],check=True)
        output=subprocess.check_output([str(exe),'11'],input=' '.join(map(str,vals)),text=True)
    nums=[[0,320,0,1]]+[list(map(int,l.split())) for l in output.splitlines()]
    assert all(n==(comb(31,k-1) if k else 1) for k,m,word,n in nums)
    def cost(k,m):
        return min(100+k,80+5*k,m//4)
    f=[cost(k,s) for k,s,_,_ in nums]
    bound=[f[i]+f[11-i] for i in range(6)]
    d=dict(five_maxima=nums,horizontal_upper=f,both=bound)
    c=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=time.process_time()-t+c.ru_utime+c.ru_stime
    print(d,round(cpu,3))
    if '--record' in sys.argv:(D/'projection.json').write_text(json.dumps(dict(checked=d,cpu_seconds=round(cpu,3)),indent=1)+'\n')
    else:assert d==json.loads((D/'projection.json').read_bytes())['checked']
if __name__=='__main__':main()

