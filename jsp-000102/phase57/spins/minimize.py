"""Greedy removal of entire geometrical conditions, retaining only tested UNSAT relaxations."""
import json,time,sys
from collections import Counter
import physical as p
from pysat.solvers import Glucose4

T=set(p.readrow(401)); F=p.faces
R=sorted({v for e in T for v in p.ep(e)})
D=[i for i,f in enumerate(F) if len(T&set(f))%2]
W=[i for i,f in enumerate(F) if len(T&set(f))==2]
def constraints(settings):
    cfg=dict(target=False,og=set(),qg=set(),charge_style=settings.get('mode','all'),qu=set(settings['qu']))
    for k in ['ou','no_full','parity']:cfg[k]={F[i] for i in settings[k]}
    return cfg
def test(d):
    c,meta=p.make(401,None,spins=False,roots_mode='endpoints',config=constraints(d))
    with Glucose4(bootstrap_with=c.cl) as s:
        s.conf_budget(18000);rv=s.solve_limited()
        return rv is False
def search():
    st=time.process_time()
    s=dict(qu=R,ou=D+W,no_full=D,parity=D+W,mode='high')
    assert test(s)
    tried=0; log=[]
    for key in ['qu','ou','no_full','parity']:
        current=s[key]
        for size in [32,8,2,1]:
            for i in range(0,len(current),size):
                gone=set(current[i:i+size])
                if not gone.intersection(s[key]):continue
                cand=[x for x in s[key] if x not in gone]
                if test({**s,key:cand}):s[key]=cand
                tried+=1
            current=s[key]
        print(key,len(s[key]),round(time.process_time()-st,3),flush=True)
    assert test(s)
    dest=p.HERE/'small.json'
    result={'settings':s,'cpu_s':time.process_time()-st,'calls':tried,'counts':{k:len(s[k]) for k in ['qu','ou','no_full','parity']}}
    dest.write_text(json.dumps(result,indent=1)+'\n');print(result['counts'],flush=True)
if __name__=='__main__':search()
