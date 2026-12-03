"""Check the 245 front with every labelled mask on each side, without reading its geometric generator."""
from pathlib import Path
from itertools import combinations_with_replacement
import argparse,gzip,hashlib,json,os,resource,subprocess,tempfile,time
D=Path(__file__).resolve().parent;J=D.parents[1]
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--target',type=int);args=p.parse_args()
    t=time.process_time();source=J/'phase68/eleven/lower.json.gz'
    records=json.loads(gzip.decompress(source.read_bytes()))['records']
    assert all(sum(r['degrees'])==245 and int(r['holes']).bit_count()==11 for r in records)
    full=sorted([sorted(43-x for x in t) for t in combinations_with_replacement(range(14),6) if sum(t)==13])
    patterns=[s for s in full if sum(s[-4:])<=166]
    assert len(full)==71 and len(patterns)==13 and min(245-a[0] for a in patterns)==205
    if args.target is not None:
        patterns=[patterns[args.target]];records=[r for r in records if sorted(r['degrees']) in patterns]
    ranks=[(patterns.index(sorted(r['degrees'])),int(r['holes']),*r['degrees']) for r in records]
    assert len(ranks)==len(set(ranks))
    cap=J/'phase63/transfer/caps.txt'
    buf=[cap.read_text().strip(),str(len(patterns)),*(' '.join(map(str,a)) for a in patterns),str(len(records)),*(' '.join(map(str,r)) for r in ranks)]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'full'
        subprocess.run(['g++','-O3','-std=c++20',str(D/'blind.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([exe],input='\n'.join(buf)+'\n',text=True)
    out=[list(map(int,l.split())) for l in raw.splitlines()]
    assert len(out)==len(patterns) and all(a==b for _,a,b in out)
    result=dict(sextuples=len(full),after_four=13,packet_records=len(records),cap_sha256=hashlib.sha256(cap.read_bytes()).hexdigest(),input_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                rows=[[v,*line] for v,line in zip(patterns,out)],tested=sum(v[0] for v in out),admissible_in_fixed_order=sum(v[1] for v in out))
    ch=resource.getrusage(resource.RUSAGE_CHILDREN);cost=round(time.process_time()-t+ch.ru_stime+ch.ru_utime,3)
    print(result['tested'],result['admissible_in_fixed_order'],len(records),cost)
    if args.target is None:
        dst=D/'at245.json'
        if args.record:dst.write_text(json.dumps(dict(checked=result,cpu_seconds=cost),indent=1)+'\n')
        else:assert json.loads(dst.read_bytes())['checked']==result
if __name__=='__main__':main()

