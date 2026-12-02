"""Run the small 111-edge upper-end batch using complete 55- and 56-edge catalogues."""
from pathlib import Path
from collections import Counter
import gzip,json,subprocess,tempfile,time,resource,sys
from slots import check
from catalogue import locked
P=Path(__file__).resolve().parent
def run(record):
    wall=time.monotonic();cpu=time.process_time()
    ranks=json.loads(gzip.decompress((P/'ranked.json.gz').read_bytes()));rows=[]
    for m,k,num,*_ in ranks:
        if k==111 and m.bit_count()==14:rows.append([m,num])
        if len(rows)==34:break
    reps=locked()
    raw='\n'.join([str(len(reps)),*[f'{k} {w%(1<<64)} {w>>64}' for k,w,_ in reps],*[str(m) for m,num in rows]])+'\n'
    with tempfile.TemporaryDirectory() as t:
        features=Path('/proc/cpuinfo');flags=features.read_text().split() if features.is_file() else []
        exe=Path(t)/'both';subprocess.run(['g++','-std=c++20','-O3',*['-m'+f for f in ('popcnt','bmi2') if f in flags],str(P/'both.cpp'),'-o',exe],check=True)
        out=subprocess.check_output([exe],input=raw.encode(),timeout=40).splitlines()
    ed=[(x,x|1<<i) for i in range(5) for x in range(32) if not x>>i&1]
    es=sorted(ed)
    tested=[]
    for (m,num),row in zip(rows,out,strict=True):
        origin,s,*r=row.split();assert int(origin)==m;v=list(map(int,r));status=s.decode()
        if status=='YES':
            d,steps,alo,ahi,blo,bhi=v
            physical=[]
            for w in [alo|ahi<<64,blo|bhi<<64]:physical.append(sum(1<<es.index(e) for j,e in enumerate(ed) if w>>j&1))
            check(physical,m,111)
        else:assert status=='NONE' and v[-1]==557*3840
        tested.append([m,111,num,status,*v])
    facts=dict(status=dict(Counter(x[3] for x in tested)),rows=tested)
    dest=P/'both.json';u=resource.getrusage(resource.RUSAGE_CHILDREN)
    if record:dest.write_text(json.dumps(dict(checked=facts,cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,3),
           wall=round(time.monotonic()-wall,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:assert facts==json.loads(dest.read_bytes())['checked']
    print(facts['status'],round(time.monotonic()-wall,3))
if __name__=='__main__':run('--record' in sys.argv)
