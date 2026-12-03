"""Unbalanced seven-dimensional 52+247 facets, without a second shore."""
import argparse,collections,gzip,hashlib,itertools,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1];S=J/'phase69/middle'
sys.path.insert(0,str(S))
from terminal import cpu,check_witness,encode
def read(p):return json.loads(gzip.decompress(p.read_bytes()))['checked']
def sha(dat):return hashlib.sha256(dat).hexdigest()
def permute(mask,seq):
    return sum(1<<sum(((x>>q)&1)<<j for j,q in enumerate(seq)) for x in range(64) if mask>>x&1)
def split(h):return [min(z,12-z)for z in (sum(1 for x in range(64)if h>>x&1 and x>>j&1)for j in range(6))]
def inputs(balanced=False):
    reg=collections.defaultdict(dict);skipped=0
    files=[S/'frontier.json.gz']+[S/f'rows-{i}.json.gz'for i in [39,40,41]]
    front=read(files[0])['spectra']
    for minimum,f in zip([39,40,41],files[1:]):
        rows=read(f)['rows']
        for b in front:
            if b['near'][0]!=minimum:continue
            for i in itertools.chain.from_iterable(b['remaining_ids'].values()):
                index,h,*q=rows[i];h=int(h,16)
                assert sorted(q)==b['near'] and index==b['index'] and h.bit_count()==12 and sum(q)==247
                if (min(split(h))==6)!=balanced:skipped+=1;continue
                seq=sorted(range(6),key=lambda x:q[x])
                reg[tuple(sorted(q))].setdefault(permute(h,seq),[]).append([minimum,i])
    result=[]
    for q,avail in sorted(reg.items()):
        # Explicit permutations and 64 translations of one mask are sufficient.
        perms=[p for p in itertools.permutations(range(6))if all(q[j]==q[d]for j,d in enumerate(p))]
        while avail:
            mask=min(avail);orbit=set();matched=[]
            for p in perms:
                v=permute(mask,p);points=[x for x in range(64) if v>>x&1]
                for tr in range(64):orbit.add(sum(1<<(x^tr)for x in points))
            for h in orbit:matched+=avail.pop(h,[])
            result.append(dict(q=list(q),holes=hex(min(orbit)),orig=sorted(matched)))
    assert sum(len(a['orig'])for a in result)+skipped==3565
    nb=3565-skipped if balanced else skipped
    print('balanced rows',nb,'unbalanced rows',3565-nb,'charts',len(result),flush=True)
    return dict(sources={f.name:sha(f.read_bytes())for f in files},balanced_rows=nb,charts=result)
if __name__=='__main__' and '--count' in sys.argv:
    t=cpu();print(collections.Counter(tuple(x['q'])for x in inputs()['charts']),cpu()-t)
def cnf(n,cs):return (f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in cs)).encode()
def run():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    args=p.parse_args()
    t=cpu();wall=time.monotonic();data=inputs()
    file=D/'proofs.json.gz'
    if args.record:from pysat.solvers import Solver
    else:old=read(file)['charts']
    costs=collections.Counter()
    with tempfile.TemporaryDirectory()as scratch:
        d=Path(scratch)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'check'],capture_output=True,check=True)
        for i,row in enumerate(data['charts']):
            h=int(row['holes'],16);q=row['q'];n,cs=encode(h,q);dat=cnf(n,cs)
            if args.record:
                proof=None
                for sl in ['cadical195','glucose4']:
                    with Solver(name=sl,bootstrap_with=cs,with_proof=True)as s:
                        s.conf_budget(6000);ans=s.solve_limited()
                        if ans is None:continue
                        if ans is True:proof=check_witness(set(s.get_model()),h,q)
                        if ans is False:proof='\n'.join(s.get_proof())+'\n'
                        break
            else:sl,ans,proof=map(old[i].get,['solver','sat','evidence'])
            row.update(nv=n,nc=len(cs),sha256=sha(dat),solver=sl,sat=ans,evidence=proof)
            if ans is False:
                (d/'f').write_bytes(dat);(d/'p').write_bytes(proof.encode())
                rv=subprocess.run([d/'check','f','p','-C'],cwd=d,capture_output=True,check=True)
                assert b's VERIFIED'in rv.stdout
            if ans is True:
                ed=set(map(tuple,proof))
                bonds=[(x+s,(x^(1<<j))+s)for x in range(64)for j in range(6)if not x>>j&1 for s in [0,64]]
                assert check_witness({i for i,e in enumerate(bonds,1)if e in ed},h,q)==proof
            costs[str(ans)]+=1
            if i%50==49:print(i+1,round(cpu()-t,3),costs,flush=True)
    out=dict(checked=data,cpu_s=round(cpu()-t,3),wall_s=round(time.monotonic()-wall,3),peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if args.record:file.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
    else:assert data==read(file)
    print(costs,[i for i,r in enumerate(data['charts'])if r['sat']is not False],{k:v for k,v in out.items()if k!='checked'})
if __name__=='__main__' and '--count' not in sys.argv:run()


