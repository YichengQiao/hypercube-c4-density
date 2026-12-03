from pathlib import Path
import subprocess,sys
P=Path(__file__).resolve().parent.parent/'radius'
sys.path.insert(0,str(P))
from rows import groups
def seeds(t):
    src=(P/'seed.cpp').read_text().replace('t<=12','t<=15')
    (t/'seed.cpp').write_text(src)
    subprocess.run(['g++','-I',str(P),'-O3','-std=c++20','-mpopcnt',t/'seed.cpp','-o',t/'seed'],check=True)
    need={(28,11),(30,12)}
    for v,a,b,k,l,s,R in groups(17): 
        if v>=3:need.update([(a,k),(b,l)])
    for d,n in sorted(need):
        u=subprocess.check_output([t/'seed',str(n),str(d)],timeout=120)
        (t/f's{d}_{n}').write_bytes(u)
        print(d,n,len(u.splitlines()),flush=True)
    for d,n in ((28,11),(30,12)):
        assert not (t/f's{d}_{n}').stat().st_size
if __name__=='__main__':
    t=Path('/tmp/mid82');t.mkdir(exist_ok=True);seeds(t)
