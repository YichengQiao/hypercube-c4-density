"""Project the complete 131+132 far direction spectra onto pointed twelve-hole near facets."""
import argparse, collections, gzip, hashlib, itertools, json, resource, subprocess, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def sha(b): return hashlib.sha256(b).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def inputs():
    banks={};high={}
    digests={}
    for n in (131,132):
        src=J/f'phase64/census/atlas{n}.json.gz'
        blob=src.read_bytes();digests[src.name]=sha(blob);book=json.loads(gzip.decompress(blob))
        banks[n]={tuple(sorted(x.bit_count() for x in row[:6])) for row in book['graphs']}
        high[n]=sorted(m for m,*_ in book['crossing_masks'] if m.bit_count() in (7,8))
    far={tuple(sorted(x+y for x,y in zip(a,b))) for a in banks[131] for d in banks[132] for b in set(itertools.permutations(d))}
    near=sorted([sorted(85-x for x in v) for v in far])
    admissible=[v for v in near if v[0]>=247-208 and v[-1]<=44 and sum(v[-4:])<=168]
    universal=[list(v) for v in itertools.combinations_with_replacement(range(39,45),6) if sum(v)==247 and sum(v[-4:])<=168]
    assert len(near)==196 and admissible==universal and len(universal)==21
    caps=J/'phase63/transfer/caps.txt';digests[caps.name]=sha(caps.read_bytes())
    return high,near,admissible,caps,digests
def run():
    p=argparse.ArgumentParser();p.add_argument('minimum',type=int,choices=[39,40,41]);p.add_argument('--counts',action='store_true');p.add_argument('--record',action='store_true');args=p.parse_args()
    t=cpu();high,v,a,c,digests=inputs();a=[s for s in a if s[0]==args.minimum]
    extra=[str(len(high[n]))+' '+' '.join(map(str,high[n])) for n in (131,132)]
    payload=c.read_bytes()+('\n'+'\n'.join(extra)+'\n'+str(len(a))+'\n'+'\n'.join(' '.join(map(str,w)) for w in a)+'\n').encode()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'middle'
        subprocess.run(['g++','-O3','-std=c++20','-mbmi2',str(D/'scan.cpp'),'-o',exe],check=True)
        proc=subprocess.run([exe]+(['count'] if args.counts else []),input=payload,capture_output=True,check=True)
    details=[list(map(int,s.split())) for s in proc.stderr.splitlines()]
    boards=[]
    for l in proc.stdout.splitlines():
        i,m,*e=map(int,l.split())
        assert m.bit_count()==12 and len(e)==6 and sorted(e)==a[i]
        boards.append([i,hex(m),*e])
    assert len(boards)==len(set(tuple(r) for r in boards))
    counts=collections.Counter(r[0] for r in boards)
    result=dict(source_sha256=digests,far_spectra=len(v),near_sextuples=a,search_stats=details,
                counts=[counts[i] for i in range(len(a))],rows=boards)
    target=D/f'{"estimate" if args.counts else "rows"}-{args.minimum}.json.gz'
    usage=dict(cpu_s=round(cpu()-t,3),largest_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if args.record:target.write_bytes(gzip.compress(json.dumps(dict(checked=result,usage=usage),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(target.read_bytes()))['checked']==result
    print(args.minimum,details,result['counts'],len(boards),usage,flush=True)
if __name__=='__main__':run()
