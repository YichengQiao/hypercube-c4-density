"""Cold replay from this directory alone, with Python's standard library and C++20."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import argparse
import gzip
import hashlib
import json
import os
import resource
import subprocess
import tempfile
import time

P=Path(__file__).resolve().parent


def obj(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix==".gz" else p.read_bytes())


def read_word(path):
    lines=path.read_bytes().splitlines()
    es={tuple(map(int,l.split())) for l in lines}
    assert len(es)==len(lines)
    return es


def audit_graph(g):
    counts=[0]*8
    for x,y in g:
        assert 0<=x<y<256 and (x^y).bit_count()==1
        counts[(x^y).bit_length()-1]+=1
    h=[0]*5
    for i,j in combinations(range(8),2):
        a,b=1<<i,1<<j
        for x in range(256):
            if x&(a|b):continue
            u,v=x^a,x^b;t=u^b
            h[sum(e in g for e in [(x,u),(x,v),(v,t),(u,t)])]+=1
    assert sum(h)==1792 and sum(counts)==len(g)
    return dict(edges=len(g),columns=counts,squares=h)


def main(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    src=P/'source'
    sha=['00ba0454a85c3db7ecf4a76d76468ac9d2e4eb73c4fac189740272ff8cd4b6b4',
         'e2c9e8bcdb57bc64a4505a175a9d698b9139ef4c7b564797e9fcb7fd978e147d',
         '240de8e00b64137a2370f772c1c388210ae4191d9e828d93e0a88c59ba6249aa']
    for name,d in zip(['one-square.edges','facet-0.json','facet-1.json'],sha):
        assert hashlib.sha256((src/name).read_bytes()).hexdigest()==d
    seed=read_word(src/'one-square.edges')
    neg=audit_graph(seed);assert neg['edges']==683 and neg['squares']==[0,295,6,1490,1]
    positive=audit_graph(seed-{(39,167)})
    assert positive['edges']==682 and positive['squares']==[0,295,12,1485,0]
    ref={x for x,y in seed if y-x==128}-{39}
    assert len(ref)==84
    layers=[]
    for s in range(2):
        z={tuple(sorted((a%128,b%128))) for a,b in seed if a//128==b//128==s}
        variants=[]
        for adds,rem in obj(src/f'facet-{s}.json'):
            w=set(z)
            for lab in rem:
                x,d=divmod(lab,8);w.remove((x,x+(1<<d)))
            for lab in adds:
                x,d=divmod(lab,8);e=(x,x+(1<<d));assert e not in w;w.add(e)
            assert len(w)==299
            variants.append(w)
        layers.append(variants)
    winner=read_word(P/'winner.edges');physical=audit_graph(winner)
    assert winner==read_word(P/'attained.edges')
    assert physical['edges']==680 and physical['squares'][4]==0
    base=obj(P/'prices.json.gz')['checked']
    extra=obj(P/'refinement.json.gz')['checked']['rows']
    last=obj(P/'tail.json.gz')['checked']
    charts={}
    for r in extra+last:
        key=(r['side'],r['index'])
        charts.setdefault(key,[]).extend(p for _,p in r['certificates'])
    def lines():
        yield ' '.join(str(int(i in ref)) for i in range(128))
        for vs in layers:
            for w in vs:
                yield ' '.join(f'{x} {y}' for x,y in sorted(w))
        yield str(len(base['prices']))
        for r in base['prices']:
            key=r['side'],r['index'];ps=[r['prices']]+charts.get(key,[])
            assert r['denominator']==65536
            yield f'{key[0]} {key[1]} {len(ps)}'
            for i,y in enumerate(ps):
                yield str(len(y))+' '+' '.join(f'{a} {b}' for a,b in y)
                if i==0:yield ' '.join(map(str,r['refined012']))
    n,s,k=base['best'];assert n==680
    fixed={(x%128,y%128) for x,y in winner if x//128==y//128==s}
    other={(x%128,y%128) for x,y in winner if x//128==y//128==1-s}
    vset={x for x,y in winner if (x^y)==128}
    assert fixed==layers[s][k] and other<=layers[1-s][0]
    assert len(vset)==85 and len(vset&ref)>=83
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'verify'
        subprocess.run(['g++','-std=c++20','-O2',str(P/'check.cpp'),'-o',exe],check=True)
        got=subprocess.check_output([exe],input=('\n'.join(lines())+'\n').encode()).decode().split()
    all0,all1,all2,n44,n45,n46,brute=map(int,got)
    assert [all0,all1,all2]==[131,131,64] and [n44,n45,n46]==[4,3,3994]
    result=dict(fixed_layers=131,price_vectors=sum(len(v) for v in charts.values())+131,
                closed_all_boards_per_removed_count=[all0,all1,all2],
                connector_sets_per_removed_count=[44,84*946,3486*13244],
                aligned_pair_matching_44_45_46plus=[n44,n45,n46],
                brute_two_edge_deletions=brute,physical=physical,negative_control=neg,positive_control=positive,
                winner_fixed_side_and_index=[s,k],reference_overlap=len(vset&ref),
                winner_sha256=hashlib.sha256((P/'winner.edges').read_bytes()).hexdigest())
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
               peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:(P/'verified.json').write_text(json.dumps(dict(checked=result,cost=usage),indent=1)+'\n')
    else:assert obj(P/'verified.json')['checked']==result
    print(json.dumps(dict(checked=result,cost=usage)))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');main(ap.parse_args().record)
