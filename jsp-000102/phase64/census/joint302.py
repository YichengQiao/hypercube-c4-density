from pathlib import Path
from itertools import permutations
import argparse, gzip, json, subprocess, tempfile, time, resource
D=Path(__file__).resolve().parent
def upper_orbits(cs,periods):
    # Relabel both the known width-26 mask and the opposite half: keep 42/46 axis blocks.
    by={};representatives={}
    for i,(g,p) in enumerate(zip(cs,periods)):
        if not p:continue
        w=((1<<64)-1)^g[6]
        if w not in by:
            row=len(representatives);representatives[row]=w
            for a in permutations(range(3)):
                for b in permutations(range(3,6)):
                    axes=a+b;xs=[sum((x>>k&1)<<j for k,j in enumerate(axes)) for x in range(64) if w>>x&1]
                    for t in range(64):
                        z=sum(1<<(v^t) for v in xs);assert by.get(z,row)==row;by[z]=row
        yield i,by[w],representatives[by[w]]
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');o=p.parse_args()
    cs=json.loads((D/'facet302.json').read_bytes())['classes'];ps=json.loads((D/'period302.json').read_bytes())['fixed_half_periods']
    roles=list(upper_orbits(cs,ps));reps={j:w for i,j,w in roles}
    words=gzip.decompress((D/'period302-open.txt.gz').read_bytes())
    data=(D.parents[1]/'phase63/transfer/caps.txt').read_bytes()+b'\n'+str(len(words.splitlines())).encode()+b'\n'+words
    data+=''.join(f'{j} {m:x}\n' for j,m in reps.items()).encode()
    st=time.monotonic()
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'joint';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'joint302.cpp','-o',exe],check=True)
        result=subprocess.run([exe],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    print(result.stderr.decode(),flush=True);ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    value=dict(roles=roles,classes=len(reps),rows=result.stderr.decode().splitlines())
    for name,raw in [('joint302.json',json.dumps(value,indent=1).encode()+b'\n'),('joint302-open.txt.gz',result.stdout)]:
        f=D/name
        if o.record:f.write_bytes(gzip.compress(raw,mtime=0) if f.suffix=='.gz' else raw)
        else:assert (gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())==raw
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-st,3),'rss_kib',ch.ru_maxrss,flush=True)
if __name__=='__main__':main()
