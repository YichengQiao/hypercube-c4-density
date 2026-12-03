"""Independent physical replay of the previous eleven-crossing catalogue."""
import sys,tempfile,resource,time,subprocess,gzip,json
from pathlib import Path
D=Path(__file__).resolve().parent
root=D.parents[1]
sys.path.insert(0,str(root/'phase80'/'ledger'))
import full

def run():
    if not __debug__:raise ValueError('enable assertions')
    buf=gzip.decompress((D/'words.txt.gz').read_bytes())
    assert full.sha(buf)=='c5f516d8e99e078558ef66554b77525791b1b96d6704ac8ca63daa4dcc099896'
    with tempfile.TemporaryDirectory() as temp:
        t=Path(temp)
        subprocess.run(['g++','-std=c++20','-O3','-march=native',str(root/'phase79/lights/altmarks.cpp'),'-o',str(t/'altmarks')],check=True)
        full.field.make(t)
        data=full.check(t,'eleven',buf)
        assert data['counts'][0]==5618
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    r=dict(data=data,cpu_s=time.process_time()+u.ru_utime+u.ru_stime,
           peak_kib=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=D/'checked.json'
    if '--record'in sys.argv:f.write_text(json.dumps(r,indent=2)+'\n')
    else:assert json.loads(f.read_bytes())['data']==data
    assert not data['live']
if __name__=='__main__':run()
