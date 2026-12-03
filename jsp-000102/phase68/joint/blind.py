"""Full labelled audit, with no orbit pruning; run under Linux with a C++20 compiler."""
import collections,functools,gzip,hashlib,itertools,json,os,resource,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def main():
    st=time.process_time()
    profiles={}
    for n in (131,132):
        rr=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        profiles[n]={tuple(sorted(x.bit_count() for x in m[:6])) for m in rr}
    candidates=[]
    for n in (131,132):
        z=set()
        for t in profiles[n]:
            for b in profiles[132]:
                for bb in itertools.permutations(b):
                    a=sorted(x+y for x,y in zip(t,bb))
                    if min(a)>=42 and sum(a[:4])>=174:z.add(tuple(a))
        candidates+=sorted(z)
    assert len(candidates)==12
    controls=json.loads((D/'physical.json').read_bytes())
    cap=J/'phase63/transfer/caps.txt'
    inputs=[cap.read_text().strip(),str(len(candidates))]+[' '.join(str(85-v) for v in a) for a in candidates]+[
       str(len(controls))]+[' '.join(map(str,(candidates.index(tuple(x['far_sorted'])),int(x['holes']),*x['degrees']))) for x in controls]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'blind'
        subprocess.run(['g++','-std=c++20','-O3',str(D/'blind.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([exe],input='\n'.join(inputs)+'\n',text=True)
    obs=[list(map(int,l.split())) for l in out.splitlines()]
    assert len(obs)==12 and all(a==b for _,a,b in obs)
    data=dict(rows=[[list(v),*p] for v,p in zip(candidates,obs)],price_sha256=hashlib.sha256(cap.read_bytes()).hexdigest(),
              packet_sha256=hashlib.sha256((D/'physical.json').read_bytes()).hexdigest())
    ch=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=round(time.process_time()-st+ch.ru_utime+ch.ru_stime,3)
    if '--record' in sys.argv:(D/'blind.json').write_text(json.dumps(dict(checked=data,cpu_seconds=cpu),indent=1)+'\n')
    else:assert data==json.loads((D/'blind.json').read_bytes())['checked']
    print(obs,cpu)
if __name__=='__main__':main()

