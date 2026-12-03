"""The 24 spectra with a 38 and ordinary total 246 in the A facet, modulo coordinate isometries."""
import sys,json,time,resource
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase77'))
from decision77 import model,runner,Solver,piece,word,ge
def make():
    ed,cols,fs=model.cube(8)
    N,cs,_,_=model.compact(8,model.PROFILE)
    c=model.Counter(N);ids={e:i for i,e in enumerate(ed,1)}
    def get(axes,mask,key):
        return [f for a in axes for f in cols[a] if ed[f-1][0]&mask==key]
    names=[get([0],2,0),get(range(2,8),3,2),get(range(2,8),3,3)]
    fields=[get([a],2,0)for a in range(2,8)]
    c.clauses.extend(model.pins([c.add(x)for x in names],[51,132,132]))
    words=[c.add(x)for x in fields]
    c.top+=1;all_sat=c.top
    stars={f:[] for row in fields for f in row}
    for face in fs:
        if any((ed[z-1][0]|ed[z-1][1])&2 for z in face):continue
        for v in face:
            if v not in stars:continue
            c.top+=1;stars[v].append(c.top)
            c.clauses.extend([[-c.top,z]for z in face if z!=v])
    assert all(len(s)==6 for s in stars.values())
    for v,rs in stars.items():
        c.clauses.append([v]+rs+([-all_sat]if v in fields[0]else []))
    for j in range(2,8):
        d=1<<j
        terms=[piece(c,ids[u,u+d],ids[v,v+d],i)for i,(u,v)in enumerate(ed,1)if not (u|v)&d]
        ge(c,word(c,terms),1196)
    return c.top,cs+c.clauses,(words,all_sat),ed,cols,fs
def cases(w):
    words,all_sat=w
    for r in json.loads((D.parent/'phase73/near246/screen.json').read_bytes())['checked']['remaining']:
        if min(r)!=38:continue
        n=r.count(38)
        yield r,n,[x for (x,) in model.pins(words,r)]+[all_sat if n>1 else -all_sat]
def run(record):
    t=time.process_time();N,cs,words,e,c,f=make()
    h=runner.sha(model.dimacs(N,cs));p=D/'branches.json'
    rows=list(cases(words));assert len(rows)==24
    info=dict(cnf_sha256=h,variables=N,clauses=len(cs))
    if not record:
        old=json.loads(p.read_bytes())
        assert old['base']==info
        for row,(r,n,z)in zip(old['runs'],rows,strict=True):
            assert row['profile']==r and row['multiplicity']==n and row['units']==z and row['answer']=='UNKNOWN'
        print('Matched',len(rows),'cases',h)
        return
    out=[]
    for r,n,z in rows:
        start=time.process_time()
        with Solver(name='cadical195',bootstrap_with=cs+[[i]for i in z],with_proof=True)as s:
            s.conf_budget(18000);v=s.solve_limited()
            ans={None:'UNKNOWN',False:'UNSAT',True:'SAT'}[v]
            out.append(dict(profile=r,multiplicity=n,units=z,answer=ans,stats=s.accum_stats(),cpu=time.process_time()-start))
            print(r,n,ans,flush=True)
            if v is True:
                runner.D=D;runner.test_graph(s.get_model(),e,c,f);break
            if v is False:
                (D/f'branch{len(out)}.drat').write_text('\n'.join(s.get_proof())+'\n')
        p.write_text(json.dumps(dict(base=info,solver='cadical195',budget=18000,runs=out,
                   cpu=time.process_time()-t,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
if __name__=='__main__':run('--record'in sys.argv)
