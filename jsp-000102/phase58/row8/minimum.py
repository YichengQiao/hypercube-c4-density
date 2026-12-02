"""Delete whole physical hypotheses by incremental SAT assumptions."""
import argparse
import json
import random
import time
from pilot import HERE,T,F,touch,even,possible_full,corners,p

def activated():
    C=p.CNF(2049)
    acts={}
    def select(key,number):
        a=C.var();acts[a]=[key,number];return a
    def g(e):return e+1
    def u(e):return C.one if e in T else e+1
    costs=list(-g(e) for e in sorted(T) for _ in range(3))
    for i in possible_full:costs.append(-C.AND(u(e) for e in F[i]))
    for i in touch:
        f=F[i];a=select('parity',i)
        for w in range(16):
            if w.bit_count()%2!=int(i not in even):
                C.cl.append([-a]+[-g(e) if w>>j&1 else g(e) for j,e in enumerate(f)])
        if i in even:
            a=select('c4',i)
            C.cl.append([-a]+[-g(e) for e in f])
        a=select('opposite',i)
        x,y,z,w=map(u,f)
        for lits in ([x,w,-y,-z],[y,z,-x,-w]):
            costs.append(C.AND([a]+lits))
    for v in sorted(corners):
        th=C.thresholds([u(e) for e in p.star(v)])
        for mode in ('high','low'):
            a=select(mode,v)
            scale=[(th[6],1),(th[7],2)] if mode=='high' else [(-th[4-j],j+1) for j in range(5)]
            for l,w in scale:costs.extend([C.AND([a,l])]*w)
    C.cap(costs,len(possible_full)-1)
    return C,acts

def minimal(seed):
    from pysat.solvers import Glucose4
    start=time.process_time();c,labels=activated()
    log=[]
    with Glucose4(bootstrap_with=c.cl) as s:
        keep=sorted(labels)
        def narrow(assumptions):
            s.conf_budget(9000)
            ans=s.solve_limited(assumptions)
            if ans is False:
                core=set(s.get_core())
                return [i for i in assumptions if i in core]
            return None
        core=narrow(keep);assert core is not None
        keep=core;order=list(keep);rng=random.Random(seed);rng.shuffle(order)
        # First economize on full vertex stars, the expensive factors.
        order.sort(key=lambda i:labels[i][0] not in ('high','low'))
        for n in [16,2,1]:
            candidate=[i for i in order if i in keep]
            for k in range(0,len(candidate),n):
                remove=set(candidate[k:k+n])
                if not remove.intersection(keep):continue
                core=narrow([i for i in keep if i not in remove])
                if core is not None:keep=core
            log.append([n,len(keep)])
        assert narrow(keep) is not None
        conf={}
        for i in keep:
            typ,num=labels[i];conf.setdefault(typ,[]).append(num)
        return {'settings':conf,'seed':seed,'passes':log,'cpu':time.process_time()-start,'conflicts':s.accum_stats()['conflicts']}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('seed',type=int);ap.add_argument('--record',action='store_true');args=ap.parse_args()
    r=minimal(args.seed);dest=HERE/f'min{args.seed}.json'
    if args.record:dest.write_text(json.dumps(r,indent=1)+'\n')
    else:assert r['settings']==json.loads(dest.read_bytes())['settings']
    print({k:len(v) for k,v in r['settings'].items()},r['cpu'],r['conflicts'],flush=True)
