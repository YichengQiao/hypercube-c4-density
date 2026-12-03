import argparse,gzip,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
    rs=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+rs.ru_stime+rs.ru_utime
def sha(dat):return hashlib.sha256(dat).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def scan_input(N):
    assert 247<=N<=253
    Q=[list(q)for q in itertools.combinations_with_replacement(range(N-211,46),6) if sum(q)==N and sum(q[2:])<=170]
    c=J/'phase63/transfer/caps.txt'
    src={c.name:sha(c.read_bytes())}
    header=[c.read_text().strip()]
    for t in [131,132]:
        f=J/f'phase64/census/atlas{t}.json.gz';src[f.name]=sha(f.read_bytes())
        chart=[m for m,*_ in read(f)['crossing_masks'] if 7<=m.bit_count()<=9]
        header+=[f'{len(chart)} '+' '.join(map(str,chart))]
    return Q,header,src

def main():
    p=argparse.ArgumentParser();p.add_argument('N',type=int);p.add_argument('--record',action='store_true')
    p.add_argument('--count',action='store_true');p.add_argument('--minimum',type=int)
    a=p.parse_args();wall=time.monotonic();start=cpu()
    Q,header,src=scan_input(a.N);by={}
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'sc'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'scan.cpp','-o',exe],check=True)
        for m in sorted({s[0] for s in Q}):
            if a.minimum and a.minimum!=m:continue
            group=[s for s in Q if s[0]==m]
            data='\n'.join(header+[str(len(group))]+[' '.join(map(str,q))for q in group])+'\n'
            l=subprocess.run([exe,str(a.N)]+(['0'] if a.count else []),input=data,text=True,capture_output=True,check=True)
            stats=[list(map(int,r.split()))for r in l.stderr.splitlines()]
            rows=[]
            for line in l.stdout.splitlines():
                idx,H,*q=map(int,line.split())
                assert H.bit_count()==13 and sorted(q)==group[idx]
                rows.append([hex(H),*q])
            rows.sort()
            by[str(m)]=dict(group=group,stats=stats,rows=rows)
            print(a.N,m,len(group),stats,len(rows),round(cpu()-start,3),flush=True)
    if a.count or a.minimum:return
    checked=dict(src=src,groups=by)
    rec=dict(checked=checked,cpu_s=round(cpu()-start,3),wall_s=round(time.monotonic()-wall,3),
             peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/f'rows-{a.N}.json.gz'
    if a.record:dest.write_bytes(gzip.compress(json.dumps(rec,separators=(',',':')).encode(),mtime=0))
    else:assert read(dest)['checked']==checked
if __name__=='__main__':main()

