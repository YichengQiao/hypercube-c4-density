"""Exact extension CNFs for two fixed seven-facets. Use any importable python-sat 1.9.dev25."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse, gzip, json, os, resource, subprocess, sys, tempfile, time
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4
import pysat

D=Path(__file__).resolve().parent
SOURCE=D/'checked.json'
LIMIT=40000

def geometry():
    edges=[(x,x+(1<<i)) for i in range(8) for x in range(256) if not x>>i&1]
    at={e:i for i,e in enumerate(edges,1)}
    faces=[]
    for x in range(256):
        for i,j in combinations(range(8),2):
            si,sj=1<<i,1<<j
            if x&(si|sj):continue
            faces.append([at[x,x+si],at[x,x+sj],at[x+si,x+si+sj],at[x+sj,x+si+sj]])
    assert len(edges)==1024 and len(at)==1024 and len(faces)==1792
    return edges,faces

def formula(row,edges,faces):
    far=set(tuple(e) for e in row['edges'])
    clauses=[[-lit for lit in f] for f in faces]
    left=[[] for i in range(8)]
    fixed=[0]*7
    for lit,(x,y) in enumerate(edges,1):
        i=(x^y).bit_length()-1
        if y<128:
            val=(x,y) in far
            clauses.append([lit if val else -lit])
            fixed[i]+=val
        else:left[i].append(lit)
    assert fixed[6]==35 and sum(fixed)==len(far) and len(clauses)==2240
    goal=[85-fixed[i] for i in range(6)]+[53,85]
    offset=1024
    for lits,target in zip(left,goal):
        f=CardEnc.equals(lits=lits,bound=target,top_id=offset,encoding=EncType.cardnetwrk)
        offset=f.nv
        clauses+=f.clauses
    dim=(f'p cnf {offset} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()
    return clauses,dim,dict(variables=offset,clauses=len(clauses),sha256=sha256(dim).hexdigest(),far_directions=fixed,free_edge_goals=goal)

def verify_true(model,row,edges,faces):
    e=[p for k,p in enumerate(edges,1) if k in model]
    assert len(e)==683 and all(sum(v in model for v in f)<4 for f in faces)
    assert sorted(p for p in e if p[1]<128)==sorted(map(tuple,row['edges']))
    sizes=[sum((x^y)==1<<i for x,y in e) for i in range(8)]
    assert sizes==[85]*6+[88,85]
    return dict(directions=sizes,edges=e)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    st=time.process_time();walls=time.monotonic()
    assert pysat.__version__=='1.9.dev25'
    rows=json.loads(SOURCE.read_bytes())['checked']['graphs'][:2]
    assert [(r['origin'],r['bottom']) for r in rows]==[('atlas sample',131),('atlas sample',132)]
    edges,faces=geometry();reports=[]
    with tempfile.TemporaryDirectory() as folder:
        folder=Path(folder)
        for r in rows:
            cs,raw,info=formula(r,edges,faces)
            t=time.process_time()
            with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
                sol.conf_budget(LIMIT)
                ok=sol.solve_limited()
                info['status']='UNKNOWN' if ok is None else 'SAT' if ok else 'UNSAT'
                info['solver_statistics']=sol.accum_stats()
                if ok:
                    info['physical_witness']=verify_true(set(sol.get_model()),r,edges,faces)
                if ok is False:
                    proof=('\n'.join(sol.get_proof())+'\n').encode()
                    (folder/'f.cnf').write_bytes(raw);(folder/'p.drat').write_bytes(proof)
                    checker=folder/'check'
                    if not checker.exists():
                        subprocess.run(['gcc','-O2',str(D.parents[2]/'proof/q6_recheck/drat-trim.c'),'-o',str(checker)],capture_output=True,check=True,timeout=3)
                    proc=subprocess.run([str(checker),str(folder/'f.cnf'),str(folder/'p.drat')],capture_output=True,timeout=3)
                    assert b's VERIFIED' in proc.stdout
                    info['proof_sha256']=sha256(proof).hexdigest()
                    pf=D/f"extensions-{r['bottom']}.drat.gz"
                    if args.record:pf.write_bytes(gzip.compress(proof,mtime=0))
                    else:assert gzip.decompress(pf.read_bytes())==proof
            info['solver_cpu_seconds']=round(time.process_time()-t,4)
            reports.append(info)
    result=dict(input_sha256=sha256(SOURCE.read_bytes()).hexdigest(),pysat=pysat.__version__,solver='Glucose4',conflict_budget_per_case=LIMIT,rows=reports)
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    result['cpu_seconds_including_children']=round(time.process_time()-st+child.ru_utime+child.ru_stime,4)
    result['wall_seconds']=round(time.monotonic()-walls,4)
    dest=D/'extensions.json'
    if args.record:dest.write_text(json.dumps(result,indent=1)+'\n')
    else:
        old=json.loads(dest.read_bytes());assert result['input_sha256']==old['input_sha256']
        for r,s in zip(reports,old['rows']):
            assert {k:v for k,v in r.items() if k!='solver_cpu_seconds'}=={k:v for k,v in s.items() if k!='solver_cpu_seconds'}
    print([(r['status'],r['sha256'],r['solver_statistics']['conflicts']) for r in reports],result['cpu_seconds_including_children'])
if __name__=='__main__':main()

