"""Compare every anchored graph produced by a second implementation of six-dimensional gluing."""
from pathlib import Path
from hashlib import sha256
import json,gzip,sys,subprocess as sp,tempfile,resource,time
D=Path(__file__).resolve().parent;P=D.parent/"census"
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
def finish(name,checked,metrics,record):
    f=D/(name+".json")
    if record:f.write_text(json.dumps(dict(checked=checked,cost=metrics),indent=1)+"\n")
    else:assert json.loads(f.read_bytes())["checked"]==json.loads(json.dumps(checked))
def dual():
    t=cpu();cat=json.loads((D.parents[1]/"phase63/nextfaces/high-five.json").read_bytes())
    data="".join(f"{e} {w%(2**64)} {w>>64} {s}\n" for e,w,s in cat).encode()
    with tempfile.TemporaryDirectory() as td:
        five=Path(td)/"five"
        sp.run(["g++","-O3","-march=native","-std=c++20",D/"five.cpp","-o",five],capture_output=True,check=True)
        seeds=sp.check_output([five]);counts={k:0 for k in [54,55,56]}
        lines=seeds.splitlines()
        assert len(set(lines))==len(lines)
        for v in lines:counts[int(v.split()[0])]+=1
        assert counts=={54:103483,55:1817,56:42}
        data=str(len(lines)).encode()+b"\n"+seeds+data
        exe=Path(td)/"join"
        sp.run(["g++","-O3","-march=native","-std=c++20",D/"dual.cpp","-o",exe],check=True,capture_output=True)
        r=sp.run([exe],input=data,capture_output=True,check=True);actual={131:[],132:[]}
        for line in r.stdout.splitlines():
            k,word=line.split(b" ",1);actual[int(k)].append(word)
    out={}
    for n,lines in actual.items():
        other=gzip.decompress((P/f"anchored{n}.txt.gz").read_bytes()).splitlines()
        assert len(set(lines))==len(lines) and sorted(other)==sorted(lines)
        out[n]=dict(anchored_count=len(other),sorted_line_sha256=sha256(b'\n'.join(sorted(lines))+b'\n').hexdigest())
    info=list(map(int,r.stderr.split()))
    out['candidate_board_counts']=info[:2];out['independent_five_roots']=counts;out['sorted_five_sha256']=sha256(b'\n'.join(sorted(seeds.splitlines()))+b'\n').hexdigest();assert [len(actual[i]) for i in (131,132)]==info[2:]
    metrics=dict(cpu_s=round(cpu()-t,3),peak_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    finish('gluing',out,metrics,'--record' in sys.argv);print(out,metrics,flush=True)
if __name__=="__main__":dual()

