"""Test the separate physical score requirements, using all switch roles."""
import json
import sys
import time
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'phase57/spins'))
import physical as p

T=set(p.readrow(8))
F=p.faces
touch=[i for i,f in enumerate(F) if set(f)&T]
even=[i for i in touch if len(set(F[i])&T)%2]
possible_full=[i for i in touch if len(set(F[i])&T)>=2]
endpoints={v for e in T for v in p.ep(e)}
corners=endpoints|{v for i in even for e in F[i] for v in p.ep(e)}

def solve(settings,budget=16000):
    from pysat.solvers import Glucose4
    config=dict(settings)
    for k in ('ou','og','parity','no_full'):
        if k in config:config[k]={F[i] for i in config[k]}
    start=time.process_time()
    c,_=p.make(8,None,spins=False,roots_mode='empties',config=config)
    with Glucose4(bootstrap_with=c.cl) as s:
        s.conf_budget(budget)
        res=s.solve_limited()
        model=s.get_model() if res else None
        selected=sorted(e for e in p.edges if model[e]==e+1) if res else None
        if selected is not None:
            ext=c.extend_raw(selected)
            assert all(any(ext[abs(l)]==(l>0) for l in cl) for cl in c.cl)
        return dict(status={True:'SAT',False:'UNSAT',None:'UNKNOWN'}[res],conflicts=s.accum_stats()['conflicts'],
                    cpu=round(time.process_time()-start,5),n=c.n,clauses=len(c.cl),selected=selected)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--mode',default='union',choices=['union','target','union_high','union_low','both','endpoints'])
    parser.add_argument('--conflicts',type=int,default=5000)
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    def write(obj):return json.dumps(obj,separators=(',',':'))
    entries={}
    for name,settings in [('union',{'target':False,'qg':[],'og':[]}),
                          ('target',{'union':False,'qu':[],'ou':[]}),
                          ('union_high',{'target':False,'qg':[],'og':[],'charge_style':'high'}),
                          ('union_low',{'target':False,'qg':[],'og':[],'charge_style':'low'}),
                          ('both',{}),('endpoints',{'qu':endpoints,'qg':endpoints})]:
        if name!=args.mode:continue
        r=solve(settings,args.conflicts)
        print(name,r['status'],r['conflicts'],r['cpu'],flush=True)
        entries[name]=r
    if args.record:(HERE/('pilot-'+args.mode+'.json')).write_text(write(entries)+'\n')
