"""Match two hypothetical 132-edge supersets of the two far Q6 sheets.
Two extra edges are allowed in total beyond the required far direction counts."""
import argparse,collections,gzip,hashlib,json,subprocess,tempfile,resource,time
from pathlib import Path
from price import near_faces,P,J
def small(G):return [sum(1<<d for d in range(6) if tuple(sorted((x,x^(1<<d)))) in G) for x in range(64)]
def atlas(r):
    a=[]
    for x in range(64):
        m=0
        for i in range(6):
            at=(x&((1<<i)-1))|((x>>(i+1))<<i)
            m|=(r[i]>>at&1)<<i
        a.append(m)
    return a
def main():
    q=argparse.ArgumentParser();q.add_argument('--record',action='store_true');q.add_argument('--limit',type=int,default=74);a=q.parse_args()
    st=time.monotonic();start=resource.getrusage(resource.RUSAGE_CHILDREN);cpu0=time.process_time()
    B=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);prog=d/'far'
        subprocess.run(['g++','-O3','-std=c++20',J/'phase68/construction/far.cpp','-o',prog],check=True)
        (d/'atlas').write_text(''.join(' '.join(map(str,[i,*atlas(r)]))+'\n' for i,r in enumerate(B)))
        lines=[]
        for i,M in enumerate(near_faces()[:a.limit]):
            sheets=[{(x%64,y%64) for x,y in M if x//64==y//64==l} for l in (0,1)]
            lines.append([i,2,*small(sheets[0]),*small(sheets[1])])
        (d/'roots').write_text(''.join(' '.join(map(str,z))+'\n' for z in lines))
        out=subprocess.run([prog,d/'atlas',d/'roots',d/'results'],capture_output=True,text=True,check=True)
        data=(d/'results').read_bytes()
    summary=[[int(x) for x in line[2:].split()] for line in data.splitlines() if line.startswith(b'N ')]
    dest=P/f'tops-{a.limit}.json.gz';ck=dict(rows=summary,detail_sha=hashlib.sha256(data).hexdigest(),stats=out.stderr.strip())
    end=resource.getrusage(resource.RUSAGE_CHILDREN);cpu=time.process_time()-cpu0+end.ru_stime+end.ru_utime-start.ru_stime-start.ru_utime
    if a.record:dest.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu=round(cpu,3),wall=time.monotonic()-st),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(dest.read_bytes()))['checked']==ck
    print('132-superset lower bounds',collections.Counter(x[2] for x in summary),'required <=45',out.stderr.strip(),cpu,flush=True)
if __name__=='__main__':main()
