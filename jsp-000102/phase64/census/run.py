"""Generate anchored six-cube words from the frozen, complete high five-cube catalogue."""
import argparse,json,subprocess,tempfile,time,resource,gzip
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--target",default=132,type=int,choices=[131,132])
    ap.add_argument("--stride",type=int,default=1);ap.add_argument("--pilot",action="store_true");ap.add_argument("--record",action="store_true");opt=ap.parse_args()
    cat=json.loads((D.parents[1]/"phase63/nextfaces/high-five.json").read_bytes())
    inp="".join(f"{k} {w%2**64} {w>>64} {s}\n" for k,w,s in cat).encode()
    t=time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/"six";subprocess.run(["g++","-std=c++20","-O3","-march=native",D/"six.cpp","-o",exe],check=True,capture_output=True)
        with tempfile.TemporaryFile() as stream:
            x=subprocess.run([exe,str(opt.target),str(opt.stride),str(int(opt.pilot))],input=inp,stdout=stream,stderr=subprocess.PIPE,check=True)
            info=x.stderr.decode().splitlines();print("\n".join(info),flush=True)
            if not opt.pilot:
                stream.seek(0);words=stream.read();nb=sum(int(s.split()[6]) for s in info if s.startswith("case"))
                assert len(words.splitlines())==nb
                packet=gzip.compress(words,mtime=0);path=D/f"anchored{opt.target}.txt.gz"
                if opt.record:path.write_bytes(packet)
                else:assert gzip.decompress(path.read_bytes())==words
    child=resource.getrusage(resource.RUSAGE_CHILDREN);cost=dict(cpu_s=round(time.process_time()+child.ru_utime+child.ru_stime,3),wall_s=round(time.monotonic()-t,3),peak_kib=child.ru_maxrss)
    if opt.record:
        (D/f"run{opt.target}-{opt.stride}.json").write_text(json.dumps(dict(lines=info,cost=cost),indent=1)+"\n")
    print(cost,flush=True)
if __name__=="__main__":main()
