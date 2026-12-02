"""Independent certificate replay: physical generator inputs, placements and raw edges."""
from pathlib import Path
from itertools import combinations
import argparse
import hashlib
import json
import os
import resource
import subprocess
import tempfile
import time

P=Path(__file__).resolve().parent


def audit(edges,n):
    assert len(edges)==len(set(edges))
    edges=set(edges)
    direction=[0]*n; faces=[0]*5
    for x,y in edges:
        assert 0<=x<y<1<<n and (x^y).bit_count()==1
        direction[(x^y).bit_length()-1]+=1
    for x in range(1<<n):
        zeros=[1<<i for i in range(n) if not x>>i&1]
        for a,b in combinations(zeros,2):
            walk=[x,x^a,x^a^b,x^b,x]
            faces[sum(tuple(sorted((v,w))) in edges for v,w in zip(walk,walk[1:]))]+=1
    return [direction,faces]


def row(E):
    z=[0]*7
    for v in range(128):
        if v.bit_count()&1:continue
        for i in range(7):
            u=v^(1<<i)
            if (min(u,v),max(u,v)) in E:z[i]|=1<<(v&63)
    return ' '.join(map(str,z))


def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});start=time.monotonic()
    scan=json.loads((P/'scan.json').read_bytes())['checked']
    trim=json.loads((P/'trim.json').read_bytes())['checked']
    bits=[int(c) for c in scan['bits']]
    E=set()
    for v in range(128):
        for i in range(7):
            if v>>i&1:continue
            w=v+(1<<i)
            zeros=sum(v>>j&1 for j in range(i))
            if (zeros+bits[v]+bits[w])%2:E.add((v,w))
    counts,gs=audit(E,7);assert sum(counts)==304 and gs[0]==gs[2]==gs[4]==0
    seed=[tuple(map(int,l.split())) for l in (P/'source/one-square.edges').read_bytes().splitlines()]
    negative=audit(seed,8);assert negative[1]==[0,295,6,1490,1]
    payload=['131',row(E)];layers={}
    for s in range(2):
        orig={(z[0]%128,z[1]%128) for z in seed if all(x//128==s for x in z)}
        edits=json.loads((P/'source'/f'facet-{s}.json').read_bytes())
        for index,(add,drop) in enumerate(edits[1:],1):
            g=set(orig)
            for q in drop:
                x,d=divmod(q,8);g.remove((x,x^(1<<d)))
            for q in add:
                x,d=divmod(q,8);e=x,x^(1<<d);assert e not in g;g.add(e)
            assert len(g)==299 and audit(g,7)[1][4]==0
            payload.append(row(g));layers[s,index]=g
    assert len(payload)==133
    files=[]
    for w in trim['witnesses']:
        data=(P/w['file']).read_bytes()
        assert hashlib.sha256(data).hexdigest()==w['sha256']
        g=[tuple(map(int,l.split())) for l in data.splitlines()]
        ds,fs=audit(g,8);assert [ds,fs]==[w['spectrum'],w['squares']] and fs[4]==0
        sizes=[sum(a//128==b//128==s for a,b in g) for s in range(2)]
        assert len(g)==w['edges'] and sorted(sizes) in [[299,304],[298,300],[297,301]]
        if len(g)==674:
            assert sorted(ds[:7])==[85]*6+[88] and ds[7]==76
            win=trim['tested'][-1];label=tuple(win['partner']);shift=win['translation'];p=win['axis_map']
        else:
            win=next(r for r in scan['rows'] if r['all'][0]==scan['min_all'])
            label=(win['side'],win['index']);_,shift,_,*p=win['all']
        mv=[shift^sum((1<<p[i]) for i in range(7) if x>>i&1) for x in range(128)]
        partner={tuple(sorted((mv[x],mv[y]))) for x,y in layers[label]}
        L={(x,y) for x,y in g if y<128};U={(x-128,y-128) for x,y in g if x>=128}
        assert L<=E and U<=partner and len(L)==sizes[0] and len(U)==sizes[1]
        files.append([w['file'],sizes,ds,fs])
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'audit'
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(P/'audit.cpp'),'-o',exe],check=True)
        raw=subprocess.check_output([exe],input=('\n'.join(payload)+'\n').encode())
    out=list(map(int,raw.split()))
    assert out[:5]==[84510720,2300928,2497536,865,911]
    facts=dict(placements=out[0],admissible=out[1],marked=out[2],rare=out[3],rare_marks=out[4],
               independent_partition_nodes=out[5],scalar_matching_calls=out[6],mother_directions=counts,
               mother_squares=gs,physical_witnesses=files,negative_control=negative)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
               peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:(P/'audit.json').write_text(json.dumps(dict(checked=facts,cost=usage),indent=1)+'\n')
    else:assert json.loads((P/'audit.json').read_bytes())['checked']==facts
    print(out,usage,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
