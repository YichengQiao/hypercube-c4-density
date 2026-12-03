"""Search a 13-hole family, then independently verify the best seven-cube."""
import argparse,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
def audit(data):
    G=[tuple(map(int,r.split()))for r in data.splitlines()]
    assert len(G)==len(set(G))
    hist=[0]*5;s=[0]*7;A=[set()for x in range(128)]
    for x,y in G:
        assert 0<=x<y<128 and (x^y).bit_count()==1
        A[x].add(y);A[y].add(x);s[(x^y).bit_length()-1]+=1
    assert all(len(A[x]&A[y])<=1 for x in range(128)for y in range(x))
    for a,b in itertools.combinations([2**i for i in range(7)],2):
        for x in range(128):
            if x&(a|b):continue
            hist[len({x+a,x+b}&A[x])+len({x+a,x+b}&A[x+a+b])]+=1
    assert s[6]==51 and sum(hist)==672 and not hist[4]
    holes=[x for x in range(64)if x+64 not in A[x]]
    blocks=[sum(1 for t in A[x] if t+64 in A[t] and t+64 in A[x+64])for x in holes]
    return dict(blocks=blocks,holes=holes,columns=s,edges=len(G),squares=hist,sha256=hashlib.sha256(data).hexdigest())
def find():
    src=(D.parents[1]/'phase68/construction/gauges.cpp').read_text().replace('11,12,28,29','13').replace('h<20?54:66','54')
    with tempfile.TemporaryDirectory()as td:
        d=Path(td);(d/'run.cpp').write_text(src)
        subprocess.run(['g++','-std=c++20','-O3',d/'run.cpp','-o',d/'a'],check=True)
        out=subprocess.check_output([d/'a','1000','4000',d/'words'],text=True).strip()
        s=max(tuple(map(int,row.split()))for row in (d/'words').read_text().splitlines())
    _,score,h,_,spin,_=s
    g=[]
    for x in range(64):
        if not h>>x&1:g.append((x,x+64))
        for i in range(6):
            y=x^2**i
            if y<x:continue
            b=((x%2**i).bit_count()^spin>>x^spin>>y)&1
            if not b:g.append((x,y))
            if (b^h>>x^h>>y)&1:g.append((x+64,y+64))
    data=''.join(f'{x} {y}\n'for x,y in sorted(g)).encode()
    assert len(g)==243+score
    return data,dict(summary=out,source=list(s))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--find',action='store_true');args=p.parse_args()
    f=D/'q7.edges';r=D/'witness.json'
    if args.find:
        u=cpu();w=time.monotonic();data,s=find()
        s.update(audit(data))
        if f.exists():assert f.read_bytes()==data and json.loads(r.read_bytes())['checked']==s
        else:
            f.write_bytes(data)
            r.write_text(json.dumps(dict(checked=s,cpu_s=round(cpu()-u,3),wall_s=round(time.monotonic()-w,3),
                peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=2)+'\n')
    c=audit(f.read_bytes());assert all(json.loads(r.read_bytes())['checked'][k]==v for k,v in c.items());print(c)
