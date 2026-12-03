"""Inspect the regular tournament 302-edge facet using physical Q6 layers."""
import argparse, gzip, json, resource, subprocess, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--start',type=int,default=0);parser.add_argument('--stop',type=int,default=122);parser.add_argument('--record',action='store_true');o=parser.parse_args()
    root=json.loads(gzip.decompress((D/'atlas132.json.gz').read_bytes()))['graphs']
    inp=''.join(' '.join(map(str,[g[6],*g[:6]]))+'\n' for g in root).encode()
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'facet'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'facet302.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe,str(o.start),str(o.stop)],input=inp).decode().splitlines()
    found=[]
    for line in out[:-1]:
        tag,i,*values=line.split();i=int(i);*upper,joins=map(int,values);assert tag=='W'
        low,high=root[i][:6],upper
        dirs=[low[k]|high[k]<<32 for k in range(6)]+[joins]
        def on(x,k):return (dirs[k]>>((x&((1<<k)-1))|(x>>(k+1)<<k)))&1
        faces=[[sum(on(x,k) for x in range(128) for k in range(7) if k!=j and not (x>>k&1) and (x>>j&1)==s) for s in (0,1)] for j in range(7)]
        assert sorted(n for f in faces for n in f)==[128]*9+[132]*5 and faces[6]==[132]*2
        assert sorted(z.bit_count() for z in dirs)==[38,42,42,42,46,46,46]
        assert not any(on(x,k) and on(x,j) and on(x^(1<<k),j) and on(x^(1<<j),k) for x in range(128) for k in range(7) for j in range(k) if not (x&(1<<k|1<<j)))
        found.append(dirs)
    print(out[-1],flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'orbit';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'orbit302.cpp','-o',exe],check=True)
        buf=''.join(' '.join(map(str,g))+'\n' for g in found).encode()
        classes=[list(map(int,r.split())) for r in subprocess.check_output([exe],input=buf).splitlines()]
    assert sum(row[-1] for row in classes)==len(found)==int(out[-1].split()[-1]);print('classes',len(classes),'labelled',sum(r[-2] for r in classes),flush=True)
    data=dict(totals=list(map(int,out[-1].split()[1:])),rooted_boards=found,classes=classes)
    ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-start,3),'rss',ch.ru_maxrss,flush=True)
    if o.start==0 and o.stop==122:
        path=D/'facet302.json'
        if o.record:path.write_text(json.dumps(data,indent=1)+'\n')
        else:assert data==json.loads(path.read_bytes())
if __name__=='__main__':main()
