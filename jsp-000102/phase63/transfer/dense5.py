"""Exact threshold tests on Q5 crossing masks via anchored 54--56 edge layers."""
import json,hashlib,argparse,sys,time,subprocess,tempfile,resource
from pathlib import Path
from itertools import permutations
from local import HERE
def words(exe,d):
    cat=HERE.parents[1]/"phase19/catalogue";sys.path.insert(0,str(cat));import five
    src=(cat/"five.cpp").read_text();assert "int lo=55-a.m-b.m" in src
    code=d/"anchor.cpp";code.write_text(src.replace("int lo=55-a.m-b.m","int lo=54-a.m-b.m"))
    subprocess.run(["g++","-std=c++20","-O3","-mpopcnt",code,"-o",exe],check=True)
    roots,labels=five.inputs()
    ans=subprocess.run([exe,"words"],input=(" ".join(map(str,[len(roots),len(labels),*roots,*labels]))+"\n").encode(),
                       capture_output=True,check=True)
    lines=sorted(ans.stdout.splitlines(),key=lambda s:-sum(int(v).bit_count() for v in s.split()))
    assert len(lines)==105342
    return b"\n".join(lines)+b"\n"
def orbit(m):
    xs=[i for i in range(32) if m>>i&1];out=set()
    for p in permutations(range(5)):
        z=[sum(((x>>i)&1)<<k for i,k in enumerate(p)) for x in xs]
        out.update(sum(1<<(v^t) for v in z) for t in range(32))
    return sorted(out)
def test(reps,targets,limit):
    result=[];start=time.monotonic()
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);w=words(d/"anchor",d);exe=d/"test"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",HERE/"dense5.cpp","-o",exe],check=True)
        for m in reps:
            images=orbit(m)
            for k in targets:
                data=(" ".join(map(str,[k,len(images),limit,*images]))+"\n").encode()+w
                output=subprocess.check_output([exe],input=data).decode().split()
                print(m,len(images),k,output,round(time.monotonic()-start,3),flush=True)
                result.append([m,len(images),k,output])
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(rows=result,limit=limit,cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),rss_kib=u.ru_maxrss)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--masks",nargs="+",type=int,default=[18575904,18579672,18605120,19745544,19783968]);ap.add_argument("--targets",nargs="+",type=int,default=[107]);ap.add_argument("--limit",type=int,default=0);ap.add_argument("--out");a=ap.parse_args()
    result=test(a.masks,a.targets,a.limit)
    if a.out:(HERE/a.out).write_text(json.dumps(result,separators=(",",":"))+"\n")
