"""Exact finite disjunction checks, with hash-only regeneration or original packed DRATs."""
from multiple import *
def batch(a):
    start=cpu();wall=time.monotonic()
    inp=inputs()
    ids=sorted(range(len(inp)),key=lambda z:(-len(inp[z][1]),z))[a.start:a.stop]
    path=D/f'bank-{a.start}-{a.stop}.json.gz'
    raw=D/f'drat-{a.start}-{a.stop}.jsonl.gz'
    assert not(a.record and a.generate)
    assert not a.restore or (not a.record and not raw.exists())
    generate=a.generate or a.record or not raw.exists()
    if generate:from pysat.solvers import Solver
    checked=[];counts=collections.Counter()
    if not a.record:prior=read(path);a.budget=prior['budget']
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'cc'],capture_output=True,check=True)
        saved=d/'drat.tmp'
        evidence=gzip.open(saved,'wt',compresslevel=1)if a.restore or a.record else (None if generate else gzip.open(raw,'rt'))
        for j,ix in enumerate(ids):
            h,q=inp[ix]
            n,cs,gates=formula(h,q)
            doc=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in cs)).encode()
            if generate:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True) as s:
                    s.conf_budget(a.budget)
                    ans=s.solve_limited();data=''
                    if ans is True:
                        m=set(s.get_model());p=next(i for i,b in enumerate(gates)if b in m)
                        edges=sum(1<<(v-1)for v in m if 0<v<=384)
                        data=json.dumps([p,hex(edges)])
                    elif ans is False:data='\n'.join(s.get_proof())+'\n'
            else:ans,data=json.loads(next(evidence))
            if ans is False:
                (d/'f').write_bytes(doc);(d/'p').write_bytes(data.encode())
                rv=subprocess.run([d/'cc','f','p','-C'],cwd=d,capture_output=True,check=True)
                assert b's VERIFIED'in rv.stdout
            if ans is True:
                p,bits=json.loads(data)
                graph=witness(h,q[p],int(bits,16))
                if a.record:(D/'q7-300.edges').write_text(''.join('%d %d\n'%e for e in graph))
            if a.restore or a.record:evidence.write(json.dumps([ans,data])+'\n')
            checked.append([ix,hex(h),len(q),sha(doc),ans,sha(data.encode())])
            counts[str(ans)]+=1
            if j%50==49:print(ix,j+1,round(cpu()-start,2),counts,flush=True)
            if ans is True:break
        if evidence:evidence.close()
        if a.restore:assert prior['checked']==checked
        if a.restore or a.record:
            import shutil
            with raw.open('xb'if a.restore else 'wb')as target,saved.open('rb')as src:
                shutil.copyfileobj(src,target)
    rec=dict(checked=checked,budget=a.budget,cpu_s=round(cpu()-start,3),wall_s=round(time.monotonic()-wall,3),
             peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if a.record:path.write_bytes(gzip.compress(json.dumps(rec,separators=(',',':')).encode(),mtime=0))
    else:assert prior['checked']==checked
    print(counts,'seconds',rec['cpu_s'],'bytes',raw.stat().st_size if raw.exists()else None,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start',type=int);p.add_argument('stop',type=int);p.add_argument('--record',action='store_true')
    p.add_argument('--generate',action='store_true');p.add_argument('--budget',type=int,default=48000)
    p.add_argument('--restore',action='store_true',help='if the DRAT archive is absent, recreate after checking every digest')
    batch(p.parse_args())

