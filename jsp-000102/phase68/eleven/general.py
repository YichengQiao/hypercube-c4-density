"""All labelled near-facet spectra with 53 specified-direction edges and >=246 horizontals.
Use deletion to set 246, before placing the least of the six remaining columns last."""
import argparse,collections,gzip,hashlib,itertools,json,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def run():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--total',type=int,choices=(245,246),default=246);args=p.parse_args()
    vectors=[t for t in itertools.combinations_with_replacement(range(args.total-215,44),6) if sum(t)==args.total]
    caps=J/'phase63/transfer/caps.txt';src=D.parent/'joint/boards.cpp'
    data=caps.read_bytes()+b'\n'+str(len(vectors)).encode()+b'\n'+''.join(' '.join(map(str,t))+'\n' for t in vectors).encode()
    t=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'gen'
        subprocess.run(['g++','-O3','-std=c++20','-mbmi2',src,'-o',exe],check=True)
        out=subprocess.run([exe],input=data,capture_output=True,check=True)
    summary=out.stdout.decode().splitlines()
    rows=[]
    for line in out.stderr.splitlines():
        i,H,*e=map(int,line.split())
        assert tuple(sorted(e))==vectors[i] and H.bit_count()==11
        rows.append(dict(holes=str(H),degrees=e))
    res=dict(spectra=len(vectors),surviving=sorted((list(k),v) for k,v in collections.Counter(tuple(sorted(r['degrees'])) for r in rows).items()),
        cap_sha=hashlib.sha256(caps.read_bytes()).hexdigest(),src_sha=hashlib.sha256(src.read_bytes()).hexdigest(),records=rows,
        summaries=[[v,x] for v,x in zip(vectors,summary[1:])])
    raw=json.dumps(res,separators=(',',':')).encode();f=D/('general.json.gz' if args.total==246 else 'lower.json.gz')
    if args.record:f.write_bytes(gzip.compress(raw,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==raw
    print(len(vectors),len(rows),len(res['surviving']),res['surviving'][:20],round(time.monotonic()-t,3))
if __name__=='__main__':run()
