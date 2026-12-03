"""Independent extensional completeness check for the five feasible charts."""
import argparse, gzip, hashlib, json, subprocess, tempfile, sys, time
from pathlib import Path
from physical import P,J,BONDS,cpu,wire
sys.path.insert(0,str(J/'phase68/h11sat'))
from solve import E,formula
def complement(words,top):
    # Input bits here are the independently indexed 384 physical horizontal variables.
    # Accept exactly the assignments absent from the supplied finite catalogue.
    full=(1<<384)-1;ayes=full;anyone=0
    for w in words:ayes&=w;anyone|=w
    vary=anyone^ayes;constant=full^vary
    diff=[(-i-1 if ayes>>i&1 else i+1) for i in range(384) if constant>>i&1]
    # Balanced split of the first levels speeds propagation; all later cubes
    # still use one common variable order for ordinary reduced-BDD sharing.
    axes=sorted((i for i in range(384) if vary>>i&1),key=lambda i:(abs(len(words)-2*sum(w>>i&1 for w in words)),i))
    clauses=[];top+=1;yes=top;clauses.append([yes]);cache={}
    def build(items,depth):
        nonlocal top
        if not items:return -yes
        if depth==len(axes):return yes
        i=axes[depth];v=i+1
        lo=build([w for w in items if not w>>i&1],depth+1);hi=build([w for w in items if w>>i&1],depth+1)
        if lo==hi:return lo
        key=(v,lo,hi)
        if key not in cache:
            top+=1;z=top;cache[key]=z
            clauses.extend(([v,-z,lo],[v,z,-lo],[-v,-z,hi],[-v,z,-hi]))
        return cache[key]
    root=build(words,0);clauses.append(diff+[-root]);return top,clauses
def main():
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');opt=a.parse_args()
    if opt.record:from pysat.solvers import Solver
    start=cpu();t=time.monotonic()
    cs=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()));G=json.loads(gzip.decompress((P/'odd-words.json.gz').read_bytes()))['checked']
    edges={(x+s,y+s):i+192*(s//64) for i,(x,y) in enumerate(E) for s in (0,64)}
    perm=[edges[e] for e in BONDS];assert sorted(perm)==list(range(384))
    path=P/'closure.json.gz';old=[] if opt.record else json.loads(gzip.decompress(path.read_bytes()))['checked'];rows=[]
    with tempfile.TemporaryDirectory() as dd:
        d=Path(dd);cc=d/'c';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',cc],capture_output=True,check=True)
        for k,(idx,ws) in enumerate(G):
            h,ds,_=cs[idx];H=int(h,16);models=[sum(1<<perm[i] for i in range(384) if int(z,16)>>i&1) for z in ws]
            n,lst=formula(H,ds);N,more=complement(models,n);lst+=more;raw=wire(N,lst)
            if opt.record:
                with Solver(name='cadical195',bootstrap_with=lst,with_proof=True) as sol:
                    sol.conf_budget(18000);result=sol.solve_limited();proof=('\n'.join(sol.get_proof())+'\n').encode() if result is False else b''
            else:_,result,hexpf,sha=old[k];proof=bytes.fromhex(hexpf)
            if result is False:
                (d/'f').write_bytes(raw);(d/'p').write_bytes(proof)
                r=subprocess.run([cc,'f','p','-C'],cwd=d,capture_output=True);assert r.returncode==0 and b's VERIFIED' in r.stdout
            rows.append([idx,result,proof.hex(),hashlib.sha256(raw).hexdigest()]);print(idx,result,len(proof),flush=True)
    use=dict(cpu=round(cpu()-start,3),wall=round(time.monotonic()-t,3))
    if opt.record:path.write_bytes(gzip.compress(json.dumps(dict(checked=rows,usage=use),separators=(',',':')).encode(),mtime=0))
    else:assert rows==old
    print(use)
if __name__=='__main__':main()

