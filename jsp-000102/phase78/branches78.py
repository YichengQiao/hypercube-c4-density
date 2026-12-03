"""All 27 remaining combinations in the A facet, modulo coordinate isometries."""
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
    names=[get([0],6,0),get([0],6,4),get([2],2,0),
           get(range(2,8),3,2),get(range(2,8),3,3)]
    fields=[get([a],2,0)for a in range(3,8)]+[get(range(3,8),6,0)]
    assert list(map(len,names+fields))==[32,32,64,192,192,64,64,64,64,64,160]
    c.clauses.extend(model.pins([c.add(x)for x in names],[26,25,38,131,132]))
    words=[c.add(x)for x in fields]
    for j in range(3,8):
        d=1<<j
        terms=[piece(c,ids[u,u+d],ids[v,v+d],i)for i,(u,v)in enumerate(ed,1)if not (u|v)&d]
        ge(c,word(c,terms),1196)
    return c.top,cs+c.clauses,words,ed,cols,fs
def cases(w):
    for r in json.loads((D/'facet/ledger.json').read_bytes())['pending']:
        for n in (102,103,104):
            yield r,n,[x for (x,)in model.pins(w,r+[n])]
def run(record):
    t=time.process_time();N,cs,words,e,c,f=make()
    h=runner.sha(model.dimacs(N,cs));p=D/'branches.json'
    rows=list(cases(words));assert len(rows)==27
    info=dict(cnf_sha256=h,variables=N,clauses=len(cs))
    if not record:
        old=json.loads(p.read_bytes())
        assert old['base']==info
        for row,(r,n,z)in zip(old['runs'],rows,strict=True):
            assert row['profile']==r and row['small']==n and row['units']==z and row['answer']=='UNKNOWN'
        print('Matched',len(rows),'cases',h)
        return
    out=[]
    for r,n,z in rows:
        start=time.process_time()
        with Solver(name='cadical195',bootstrap_with=cs+[[i]for i in z],with_proof=True)as s:
            s.conf_budget(12000);v=s.solve_limited()
            ans={None:'UNKNOWN',False:'UNSAT',True:'SAT'}[v]
            out.append(dict(profile=r,small=n,units=z,answer=ans,stats=s.accum_stats(),cpu=time.process_time()-start))
            print(r,n,ans,flush=True)
            if v is True:
                runner.D=D;runner.test_graph(s.get_model(),e,c,f);break
            if v is False:
                (D/f'branch{len(out)}.drat').write_text('\n'.join(s.get_proof())+'\n')
        p.write_text(json.dumps(dict(base=info,solver='cadical195',budget=12000,runs=out,
                   cpu=time.process_time()-t,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=1)+'\n')
if __name__=='__main__':run('--record'in sys.argv)
