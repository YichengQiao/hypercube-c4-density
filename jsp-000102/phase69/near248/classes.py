"""Normalize the actual six direction quotas and the associated twelve holes together."""
import argparse,collections,gzip,json,subprocess,tempfile,time,resource
from pathlib import Path
P=Path(__file__).resolve().parent;J=P.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args();t=cpu()
    data=json.loads(gzip.decompress((P/'sections.json.gz').read_bytes()))['checked']
    raw=''.join(f'{H} '+' '.join(map(str,d))+'\n' for _,H,*d in data['rows'])
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'c';subprocess.run(['g++','-O3','-std=c++20',J/'phase68/eleven/canonical.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=raw,text=True)
    counts=collections.Counter(tuple(map(int,r.split())) for r in out.splitlines());cs=[[hex(h),list(v),freq] for (h,*v),freq in sorted(counts.items(),key=lambda z:(z[0][1:],z[0][0]))]
    f=P/'classes.json.gz'
    if a.record:f.write_bytes(gzip.compress(json.dumps(cs,separators=(',',':')).encode(),mtime=0))
    else:assert cs==json.loads(gzip.decompress(f.read_bytes()))
    print(len(cs),'from',sum(freq for _,_,freq in cs),collections.Counter(tuple(v) for _,v,_ in cs),'cpu',cpu()-t)
if __name__=='__main__':main()

