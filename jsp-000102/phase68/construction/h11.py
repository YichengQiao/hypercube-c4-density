"""Extract and independently check a Q7 with 53 heavy and 244 horizontal edges."""
import argparse, hashlib, itertools, json, subprocess, tempfile
from pathlib import Path
P = Path(__file__).resolve().parent

def audit(edges):
    assert len(edges) == len(set(edges))
    assert all(0 <= x < y < 128 and (x ^ y).bit_count() == 1 for x, y in edges)
    g = set(edges)
    deg = [sum(y-x == 1 << i for x,y in g) for i in range(7)]
    sq = [0]*5
    for a,b in itertools.combinations([1 << i for i in range(7)],2):
        for x in range(128):
            if x & (a | b): continue
            es = [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)]
            sq[sum(e in g for e in es)] += 1
    assert len(g)==297 and sum(deg[:6])==244 and deg[6]==53
    assert sum(sq)==672 and sq[0]==sq[2]==sq[4]==0
    return dict(edges=len(g),directions=deg,square_histogram=sq)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--find',action='store_true');args=ap.parse_args()
    path=P/'h11-297.edges'; receipt=P/'h11-297.json'
    if args.find:
        src=(P/'gauges.cpp').read_text().replace('for(int h:{11,12,28,29})','for(int h:{11})').replace('h<20?54:66','52')
        with tempfile.TemporaryDirectory() as d:
            t=Path(d);(t/'g.cpp').write_text(src)
            subprocess.run(['g++','-std=c++20','-O3',t/'g.cpp','-o',t/'g'],check=True)
            subprocess.run([t/'g','400','4000',t/'rows'],check=True)
            h,score,H,inside,spin,tie=map(int,(t/'rows').read_text().splitlines()[0].split())
        assert h==11 and score==52
        edges=[]
        for d in range(6):
            for x in range(64):
                if x>>d & 1: continue
                y=x^(1<<d)
                low=(((x & ((1<<d)-1)).bit_count()+(spin>>x & 1)+(spin>>y & 1)) % 2)==0
                top=bool(low ^ ((H>>x & 1)==(H>>y & 1)))
                if low: edges.append((x,y))
                if top: edges.append((x+64,y+64))
        edges.extend((x,x+64) for x in range(64) if H>>x & 1 ==0)
        raw=''.join(f'{x} {y}\n' for x,y in sorted(edges)).encode()
        item=dict(**audit(edges),holes=[x for x in range(64) if H>>x & 1],source=[h,score,H,inside,spin,tie],sha256=hashlib.sha256(raw).hexdigest())
        if path.exists():assert raw==path.read_bytes()
        else:path.write_bytes(raw)
        if receipt.exists():assert json.loads(receipt.read_bytes())==item
        else:receipt.write_text(json.dumps(item,indent=1)+'\n')
    b=path.read_bytes();edges=[tuple(map(int,r.split())) for r in b.splitlines()];v=audit(edges)
    lock=json.loads(receipt.read_bytes());assert hashlib.sha256(b).hexdigest()==lock['sha256']
    assert all(lock[k]==x for k,x in v.items());print(v,lock['sha256'])
if __name__=='__main__':main()

