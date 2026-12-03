"""Four-, five- and six-hole intersections with a 246-light twelve-hole face."""
import json,subprocess,sys,gzip,tempfile,hashlib,resource,time,collections
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def run(args):
    start=cpu();lines=[]
    for n in (131,132):
        atlas=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        lines.extend(' '.join(map(str,[n,*r[:6]]))for r in atlas)
    data='\n'.join(lines)
    with tempfile.TemporaryDirectory()as temp:
        ex=Path(temp)/'scan'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'filter.cpp','-o',ex],check=True)
        for k in ([6,5,4] if '--all' in args else [6]):
            sizes=[];out=[]
            for mode in ([],['low']):
                v=subprocess.run([ex,str(k),*mode],input=data,capture_output=True,check=True,text=True)
                rows=[[int(w)for w in a.split()]for a in v.stdout.splitlines()]
                sizes.append(v.stderr.strip());out.extend(rows)
            for row in out:
                assert len(row)==24 and row[21]==row[22]&row[23]
                for z in range(2):
                    assert sum(v.bit_count()for v in row[5*z:5*z+5]+row[10+5*z:15+5*z])+row[22+z].bit_count()==132
            hist=collections.Counter(tuple([85-r[22].bit_count()-r[23].bit_count()]+sorted(85-sum(x.bit_count()for x in r[i:20:5])for i in range(5)))for r in out)
            if k==6:assert hist=={(39,39,41,41,43,43):2,(39,41,41,41,41,43):2}
            info=dict(stats=sizes,hist=sorted([list(s),n]for s,n in hist.items()),rows=out)
            file=D/f'far{k}.json.gz';cost=round(cpu()-start,3)
            if '--record'in args:file.write_bytes(gzip.compress(json.dumps(dict(checked=info,cpu_s=cost),separators=(',',':')).encode(),mtime=0))
            else:assert json.loads(gzip.decompress(file.read_bytes()))['checked']==info
            print(k,len(out),sizes,cost)
            start=cpu()
if __name__=='__main__':run(sys.argv)
