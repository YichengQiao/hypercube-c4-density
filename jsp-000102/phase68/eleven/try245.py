"""Canonicalize the 245-edge frontier and test its physical representatives."""
import argparse,collections,gzip,hashlib,json,sys,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'h11sat'))
from solve import formula,E,dimacs,cpu
from pysat.solvers import Solver
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');a=p.parse_args();start=cpu()
    inp=json.loads(gzip.decompress((D/'lower.json.gz').read_bytes()))['records']
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'canon'
        subprocess.run(['g++','-std=c++20','-O3',D/'canonical.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=''.join(str(x['holes'])+' '+' '.join(map(str,x['degrees']))+'\n' for x in inp),text=True)
    reps=collections.Counter(tuple(map(int,r.split())) for r in out.splitlines())
    path=D/'245-proofs';path.mkdir(exist_ok=True)
    print('representatives',len(reps),'labels',sum(reps.values()),flush=True)
    rows=[];unknown=0
    for j,(key,mul) in enumerate(reps.items()):
        mask,*counts=key;n,cs=formula(mask,counts)
        with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as sol:
            sol.conf_budget(5000);ans=sol.solve_limited()
            row=dict(holes=hex(mask),degrees=counts,mul=mul,result=ans,conflicts=sol.accum_stats()['conflicts'],cnf=hashlib.sha256(dimacs(n,cs)).hexdigest())
            if ans is False:
                proof=('\n'.join(sol.get_proof())+'\n').encode();f=path/f'{j}.gz'
                if a.record:f.write_bytes(gzip.compress(proof,mtime=0))
                assert gzip.decompress(f.read_bytes())==proof;row['proof']=f.name
            if ans is None:unknown+=1
            if ans is True:
                M=set(sol.get_model());es=[]
                for i,e in enumerate(counts):
                    legal=[(x+64*l,y+64*l) for l in range(2) for k,(x,y) in enumerate(E) if k//32==i and 1+k+192*l in M]
                    assert len(legal)>=e;es.extend(legal[:e])
                es.extend((x,x+64) for x in range(64) if not mask>>x&1);es.sort()
                assert len(es)==298
                witness=D/'q7-298.json'
                if a.record:witness.write_text(json.dumps(es,separators=(',',':'))+'\n')
                assert es==list(map(tuple,json.loads(witness.read_bytes())))
            rows.append(row)
            if ans is True:break
    checked=dict(orbits=len(reps),records=len(inp),rows=rows)
    f=D/'245.json'
    if a.record:f.write_text(json.dumps(dict(checked=checked,cpu_s=cpu()-start),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==checked
    print(len(rows),'unknown',unknown,'SAT',any(x['result'] is True for x in rows),'cpu',cpu()-start)
if __name__=='__main__':main()
