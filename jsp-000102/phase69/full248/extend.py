"""Exact free far-facet and 85-site extension of each of the 74 classified near graphs."""
import argparse, collections, gzip, hashlib, itertools, json, resource, subprocess, sys, tempfile, time
from functools import lru_cache
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1];SRC=D.parent/'near248'
sys.path.insert(0,str(J/'phase67/eleven-pairs'))
from extensions import geometry, verify_true, CardEnc, EncType, pysat
from pysat.solvers import Cadical195
EDGES,FACES=geometry()
FULL=(85,)*6+(88,85)
BUDGET=3000
def sha(b): return hashlib.sha256(b).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def physical(H,word):
    G=set(); j=0
    for x in range(64):
        for d in range(6):
            if x>>d&1:continue
            for s in (0,64):
                if word>>j&1:G.add((x+s,x+s+(1<<d)))
                j+=1
        if not H>>x&1:G.add((x,x+64))
    assert j==384 and word>>384==0 and H.bit_count()==12 and len(G)==300
    return G
def counts(G):
    p=[0]*8
    for x,y in G: assert x<y and (x^y).bit_count()==1;p[(x^y).bit_length()-1]+=1
    return tuple(p)
def mapped(G):return [j if e in G else -j for j,e in enumerate(EDGES,1)]
def dim(rows):return ''.join(' '.join(map(str,c))+' 0\n' for c in rows).encode()
@lru_cache(None)
def counters(goals):
    left=[[] for _ in range(8)]
    for j,(x,y) in enumerate(EDGES,1):
        if y>=128:left[(x^y).bit_length()-1].append(j)
    assert [len(x) for x in left]==[64]*7+[128]
    n=1024;clauses=[]
    for ls,t in zip(left,goals):
        cnf=CardEnc.equals(lits=ls,bound=t,top_id=n,encoding=EncType.cardnetwrk)
        clauses+=cnf.clauses;n=cnf.nv
    return n,clauses,dim(clauses)
def formula(G,total=FULL):
    p=counts(G);goals=tuple(x-y for x,y in zip(total,p));n,ext,suffix=counters(goals)
    cs=[[-lit for lit in f] for f in FACES]
    cs.extend([j] for j,e in zip(mapped(G),EDGES) if e[1]<128)
    assert len(cs)==1792+448
    raw=(f'p cnf {n} {len(cs)+len(ext)}\n').encode()+dim(cs)+suffix
    return cs+ext,raw,dict(variables=n,clauses=len(cs)+len(ext),bytes=len(raw),sha256=sha(raw),
        near_column=list(p[:7]),goals=list(goals))
def graphs():
    code=json.loads(gzip.decompress((SRC/'classes.json.gz').read_bytes()))
    entries=json.loads(gzip.decompress((SRC/'catalogue.json.gz').read_bytes()))['checked']['representatives']
    assert len(entries)==74
    nearfaces=[f for f in FACES if all(EDGES[j-1][1]<128 for j in f)]
    assert len(nearfaces)==672
    for i,(chart,word,size) in enumerate(entries):
        holes,quota,_=code[chart];G=physical(int(holes,16),int(word,16))
        assert counts(G)==tuple(quota)+(52,0)
        v=mapped(G);assert all(sum(v[j-1]>0 for j in f) in (1,3) for f in nearfaces)
        yield G,dict(id=i,chart=chart,holes=holes,word=word,orbit_in_chart=size,
                     edge_sha256=sha(bytes(t for edge in sorted(G) for t in edge)))
def controls(G):
    tx={x for x in range(128) if x.bit_count()%2==0}
    good=G|{(x+128,y+128) for x,y in G}|{(x,x+128) for x in tx}
    bad=set(good);x,y=min(G)
    if y in tx:x,y=y,x
    z=min(tx-{x});bad.remove((z,z+128));bad.add((y,y+128))
    assert counts(good)==counts(bad) and len(good)==664
    result=[]
    for case,expected in ((good,True),(bad,False)):
        cs,_,_=formula(G,counts(case))
        signs=mapped(case);c4=sum(all(signs[v-1]>0 for v in f) for f in FACES)
        with Cadical195(bootstrap_with=cs) as sol:ok=sol.solve(assumptions=signs)
        assert ok==expected==(not c4);result.append([ok,c4])
    return result
def solve(G,info):
    started=cpu();cs,raw,stats=formula(G);info.update(stats)
    with Cadical195(bootstrap_with=cs,with_proof=True) as solver:
        solver.conf_budget(BUDGET);ans=solver.solve_limited()
        info['stats']=solver.accum_stats()
        if ans is True:
            check=verify_true(set(solver.get_model()),dict(edges=G),EDGES,FACES)
            (D/'verified683.edges').write_text(''.join(f'{x} {y}\n' for x,y in check['edges']))
            print('SAT 683 verified',info['id'],flush=True)
        elif ans is False:
            drat=('\n'.join(solver.get_proof())+'\n').encode()
            with tempfile.TemporaryDirectory() as td:
                t=Path(td);(t/'f').write_bytes(raw);(t/'p').write_bytes(drat)
                subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',t/'check'],check=True)
                res=subprocess.run([t/'check',t/'f',t/'p'],check=True,capture_output=True)
                assert b's VERIFIED' in res.stdout
                (D/f'row-{info["id"]}.drat.gz').write_bytes(gzip.compress(drat,mtime=0))
                info['proof_sha256']=sha(drat)
        info['status']='UNKNOWN' if ans is None else 'SAT' if ans else 'UNSAT'
    return round(cpu()-started,4)
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--count',default=74,type=int);p.add_argument('--export',type=int);p.add_argument('--hashes',action='store_true')
    args=p.parse_args();assert 0<args.count<=74 and pysat.__version__=='1.9.dev25'
    started=cpu();wall=time.monotonic();rows=list(graphs())
    if args.export is not None:
        _,b,stats=formula(rows[args.export][0]);sys.stdout.buffer.write(b);return
    positive=controls(rows[0][0]);out=D/f'replay-{args.count}.json'
    if args.hashes:
        locked=json.loads(out.read_bytes())['checked'];assert positive==locked['controls']
        for (G,info),ref in zip(rows[:args.count],locked['rows'],strict=True):
            _,_,props=formula(G);info.update(props);assert all(v==ref[k] for k,v in info.items())
        print('all model and graph hashes checked',args.count);return
    refs=[];timings=[]
    for G,info in rows[:args.count]:
        sec=solve(G,info);timings.append(sec);refs.append(info)
        print(info['id'],info['status'],info['stats']['conflicts'],sec,flush=True)
        if info['status']=='SAT':break
    ck=dict(pysat=pysat.__version__,solver='CaDiCaL 1.9.5',requested_conflicts=BUDGET,controls=positive,rows=refs)
    us=dict(cpu_seconds=round(cpu()-started,4),wall_seconds=round(time.monotonic()-wall,4),
            peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,per_model_cpu=timings)
    if args.record:out.write_text(json.dumps(dict(checked=ck,usage=us),indent=1)+'\n')
    else:assert ck==json.loads(out.read_bytes())['checked']
    print(collections.Counter(v['status'] for v in refs),us['cpu_seconds'])
if __name__=='__main__':main()

