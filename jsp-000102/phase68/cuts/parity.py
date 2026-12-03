"""Exact odd horizontal directional counts on the seven surviving five-hole prisms."""
import argparse,gzip,hashlib,itertools,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(J/'phase63/nextfaces'))
from slots import formula,dimacs
from pysat.solvers import Solver

def elapsed():
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+child.ru_utime+child.ru_stime

def add_xor(rows,x,y,z):
    rows.extend(([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]))

def encoded(mask,base_hash):
    n,rows,edges=formula(mask,101)
    assert hashlib.sha256(dimacs(n,rows)).hexdigest()==base_hash
    for bit in range(5):
        group=[j+off for j,(x,y) in enumerate(edges,1) if x^y==1<<bit for off in (0,80)]
        assert len(group)==32
        acc=group[0]
        for e in group[1:]:
            n+=1;add_xor(rows,acc,e,n);acc=n
        rows.append([acc])
    return n,rows

def physical(mask,words):
    graph=set();edges=[(x,y) for x in range(32) for y in range(x+1,32) if (x^y).bit_count()==1]
    assert len(edges)==80
    for layer,word in enumerate(words):
        assert 0<=word<1<<80
        graph.update((x+32*layer,y+32*layer) for i,(x,y) in enumerate(edges) if word>>i&1)
    graph.update((x,x+32) for x in range(32) if not mask>>x&1)
    hist=[0]*5
    for b,c in itertools.combinations((1,2,4,8,16,32),2):
        for x in range(64):
            if x&(b|c):continue
            y,z,t=x+b,x+c,x+b+c
            hist[sum(e in graph for e in [(x,y),(x,z),(y,t),(z,t)])]+=1
    counts=[sum((x^y)==1<<a for x,y in graph) for a in range(6)]
    assert sum(hist)==240 and not hist[4] and counts[5]==27 and sum(counts[:5])>=101
    return counts[:5],hist

def run(record):
    start=elapsed();reader=json.loads((D/'refined.json').read_bytes())['checked']['rows']
    trials=[r for r in reader if r['holes']==5];assert len(trials)==len({r['mask'] for r in trials})==7
    expected={} if record else {r['mask']:r for r in json.loads((D/'parity.json').read_bytes())['checked']}
    truth=[];xorrows=[];add_xor(xorrows,1,2,3)
    for x,y,z in itertools.product([False,True],repeat=3):
        vals=[False,x,y,z]
        assert all(any(vals[abs(v)]==(v>0) for v in row) for row in xorrows)==(z==(x^y))
    stats=[]
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);checker=wd/'check'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        for b in trials:
            m=int(b['mask'],16);base=[a for a in b['attempts'] if a['status'] is True and a['k']==101]
            assert len(base)==1 and m.bit_count()==5
            base_counts,_=physical(m,[int(x,16) for x in base[0]['boards']])
            nv,cs=encoded(m,base[0]['hash']);raw=dimacs(nv,cs)
            fn=D/f'parity-{m:08x}.drat.gz'
            if record:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as solver:
                    solver.conf_budget(60000);ans=solver.solve_limited()
                    stats.append([b['mask'],ans,solver.accum_stats()['conflicts']])
                    if ans is True:
                        assignment={x for x in solver.get_model() if x>0}
                        words=[sum(1<<i for i in range(80) if off+i+1 in assignment) for off in (0,80)]
                        assert all(any((abs(v) in assignment)==(v>0) for v in row) for row in cs)
                    elif ans is False:
                        fn.write_bytes(gzip.compress(('\n'.join(solver.get_proof())+'\n').encode(),mtime=0))
            else:
                prior=expected[b['mask']];ans=prior['status']
                if ans is True:words=[int(x,16) for x in prior['words']]
            row=dict(mask=b['mask'],status=ans,variables=nv,clauses=len(cs),cnf_sha256=hashlib.sha256(raw).hexdigest(),prior_counts=base_counts)
            if ans is True:
                counts,hist=physical(m,words);assert all(n%2 for n in counts)
                row.update(words=list(map(hex,words)),counts=counts,square_histogram=hist)
            elif ans is False:
                gz=fn.read_bytes();(wd/'formula').write_bytes(raw);(wd/'proof').write_bytes(gzip.decompress(gz))
                p=subprocess.run([checker,'formula','proof','-C'],cwd=wd,capture_output=True)
                assert p.returncode==0 and b's VERIFIED' in p.stdout
                row.update(proof=fn.name,compressed_bytes=len(gz),proof_sha256=hashlib.sha256(gz).hexdigest())
            truth.append(row)
    path=D/'parity.json'
    if record:path.write_text(json.dumps(dict(checked=truth,discovery=stats,cpu_s=round(elapsed()-start,4)),indent=1)+'\n')
    else:assert truth==list(expected.values())
    print([(r['mask'],r['status'],r.get('counts')) for r in truth],round(elapsed()-start,4))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
