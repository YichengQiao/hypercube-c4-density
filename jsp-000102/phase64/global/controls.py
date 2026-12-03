"""Physical controls for the signed-face sum and the exact central star."""
from itertools import combinations
from math import comb
from pathlib import Path
import argparse,json,time
HERE=Path(__file__).resolve().parent
ROOT=(0,15,51)
def squares(arm):
    return sum(all(arm[v]&q==q for v in (u,u^q)) for i,j in combinations(range(8),2)
               for q in [(1<<i)|(1<<j)] for u in range(256) if u&q==0)
def fill(stars):
    arms=[0]*256
    for x,m in stars:
        for i in range(8):
            if m>>i&1:
                y=x^1<<i;arms[x]|=1<<i;arms[y]|=1<<i
    return arms
def figures(E):
    arms=fill(E);sq=squares(arms)
    if sq:return dict(squares=sq)
    data=[]
    for shore in [0,1]:
        S=L=C=O=Y=0
        for i,j in combinations(range(8),2):
            q=(1<<i)|(1<<j)
            for s in [0,1<<i,1<<j,q]:
                xs=[x for x in range(256) if x.bit_count()%2==shore and x&q==s]
                ds=[(arms[x]&~q).bit_count() for x in xs];k=sum(arms[x]==255 for x in xs)
                star=sum(comb(d,3) for d in ds);low=sum(d<=2 for d in ds);c=ds.count(6)
                assert 4*star+2*c<=632+5*low
                assert 2*star+c+3*(k%2)<=316+4*low+3*int(k%2==1 and k<c)
                S+=star;L+=low;C+=c;O+=k%2;Y+=k%2==1 and k<c
        assert 2*S+C+3*O<=35392+4*L+3*Y
        data.append([S,L,C,O,Y])
    return dict(squares=0,edges=sum(m.bit_count() for m in arms)//2,face_counts=data)
def run():
    chosen=[m for m in range(256) if m.bit_count()==5 and all(m&q!=q for q in (3,12,48))]
    mats=[fill([(x,255) for x in ROOT]+[(3,m)]) for m in chosen]
    assert len(chosen)==8 and all(squares(a)==0 for a in mats)
    bad=fill([(x,255) for x in ROOT]+[(3,chosen[0]|(3^chosen[0]&3))])
    assert squares(bad)==1
    path=HERE.parents[2]/'verification/q8_odd_square_682.json'
    g=json.loads(path.read_bytes())['edges'];stars=[(v,v^w) for v,w in g]
    qr=figures(stars);assert qr['edges']==682 and not qr['squares']
    # direct enumeration of the scalar marking inequality at every integer tuple allowed by the source bound
    cases=0
    for low in (0,1):
        for k in range(5):
            for c in range(k,5):
                for s in range(161):
                    if 4*s+2*c>632+5*low or (s+low-32-c)%3:continue
                    assert 2*s+c+3*(k%2)+6*low+3*k<=316+4*low+3*c+6*((k%2)*low)
                    cases+=1
    return dict(scalar_tuples=cases,balanced=chosen,center29=figures([(x,255) for x in ROOT]+[(3,chosen[0])]),
                extra_edge_square_count=squares(bad),published682=qr)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args();t=time.process_time()
    val=run();f=HERE/'controls.json';elapsed=round(time.process_time()-t,3)
    if a.record:f.write_text(json.dumps(dict(checked=val,cpu_s=elapsed),indent=1)+'\n')
    else:assert val==json.loads(f.read_bytes())['checked']
    print(val,elapsed)
