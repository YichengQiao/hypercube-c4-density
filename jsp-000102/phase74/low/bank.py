"""Two different coordinate systems; compare all far banks by physical containment and size."""
import sys,hashlib,json,subprocess,resource,time
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'far'))
from mass import collect
def main(path,src,record):
    now=time.monotonic()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I',path,D/'bank.cpp','-o',path/'audit'],check=True)
    rows=[]
    for i,(q,items)in enumerate(collect(132).items()):
        tag=src/('b'+str(i))
        v=list(map(int,subprocess.check_output([path/'audit',path/'bank',tag],input=' '.join(str(85-x)for x in q),text=True).split()))
        assert v[0]==sum(a*b for _,_,a,b in items)
        rows.append([i,hashlib.sha256(tag.read_bytes()).hexdigest(),v])
        print(i,v,flush=True)
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    p=D/'bank.json'
    if record:p.write_text(json.dumps(dict(checked=rows,cpu_s=r.ru_utime+r.ru_stime+time.process_time(),wall_s=time.monotonic()-now,peak_kib=r.ru_maxrss),indent=1)+'\n')
    assert json.loads(p.read_bytes())['checked']==rows
if __name__=='__main__':main(*map(Path,sys.argv[1:3]),'--record'in sys.argv)
