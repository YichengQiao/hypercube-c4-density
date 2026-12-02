"""Independent finite profile accounting and parametric inherited physical terminal."""
from fractions import Fraction as Q
import argparse, inspect, sys,time,resource
from itertools import product
from hashlib import sha256
from physical import H,J,read,checked,physical
import json
from importlib.util import spec_from_file_location,module_from_spec

def run():
    import subprocess
    phy=json.loads(subprocess.check_output([sys.executable,'-B','-c','import json,physical; print(json.dumps(physical.physical()))'],cwd=H)); phy['prices']={int(k):v for k,v in phy['prices'].items()}
    tgt=checked('phase55/bound/terminal.json')
    A=Q(tgt['A']); S=524802648499736; M=583326475086960; N=4770109643063136
    L=28743977400; L128=17249640394576; L100=222864942475072
    cost=Q(tgt['b']); assert cost>=0
    prior=checked('phase48/high/transfer.json')
    assert 0 <= A < S < M
    old=checked('phase19/geometry/final.json')['by_case']
    intact={}; ordinary={}
    for e,maxcut in enumerate((8,3,2,0,0)):
        classcost={'one':min(L+S+12*M,L100+(13-e)*S+e*M),
                   'two 128,128':2*L128+12*M,'three 100':3*L100+11*M,
                   'two 12,100':L+L100+12*M,'two 100,128':L100+L128+12*M}
        intact[e]=min(((max(classcost.get(name,0),x[e])+5)//6)*6 for name,x in old.items() if len(x)>e)
        opt=[intact[e]]
        if maxcut:
            # With no cheap, minimize separately at each allowed number of discounted facets.
            opt.extend(q*A+e*M+(14-e-q)*S for q in range(1,maxcut+1))
            opt.extend((L100+A+e*M+(12-e)*S,L+A+12*M))
        if e==0:
            opt.extend((14-k)*A+v for k,v in phy['prices'].items())
        ordinary[e]=min(opt)
    many=checked('phase19/transfer/many-5.json')['true_minima']
    for e in (5,8): ordinary[e]=min(v for exp,_,near,v,*tail in many if not near and exp==e)
    assert min(v for _,_,near,v,*tail in many if near)==N
    # Independent linear convolution of the ordinary-facet type generating function.
    pol=[{0:Q(0)}]
    for n in range(1,17):
        last=pol[-1]; values={}
        for w in range(8*n+1):
            opts=[last[w-e]+v for e,v in ordinary.items() if w-e in last]
            if opts: values[w]=min(opts)
        pol.append(values)
    records=[]
    for k,T,y in prior['local_bounds']:
        for v in range(max(0,8*k-T),113):
            e=2*v-8*k
            if e not in pol[16-k]:continue
            count=64 if k<2 else (5 if k==2 else 0)
            carried=Q(y)-2*count*max(0,Q(prior['A'])-A)
            records.append((max(carried,N*k+pol[16-k][e])+cost*(k-T-Q(v,64)),k,T,v))
    Gfloor=min(x[0] for x in records)/224
    near=Q(7,8)*cost+2*(N-14*A); inc=2*(S-A)
    opts={}
    op={r['word']:r['frontier'][0]['eligible'] for r in checked('phase54/opposite/opposite.json')}
    for row in read('phase53/price/joint.json'):
        word=row['word']; f=[q['eligible'] for q in row['frontier']]
        assert [q['lateral_at_least'] for q in row['frontier']]==list(range(len(f)))
        raw=[(1+j,inc*(84-v)) for j,v in enumerate(f)]
        raw.extend([(2,inc*(84-f[0])),(3,inc*(84-op[word])),(1,near+inc*max(57,84-f[0]))])
        opts[word]=raw
    G=min(Gfloor,A+min(x for lst in opts.values() for _,x in lst)/224)
    assert Gfloor==Q(checked('phase55/bound/floor.json')['G'])
    witness=read('phase55/bound/witness.json');assert Q(witness['A'])==A and Q(witness['b'])==cost
    assert G==Q(tgt['G']), (str(G),tgt['G'],str(Gfloor),intact,ordinary)
    reserve=224*(G-A)
    fees={h:min((x-reserve)/(14*n) for n,x in cases) for h,cases in opts.items()}
    assert fees=={h:Q(x) for h,x in tgt['extra_per_high_seven'].items()} and min(fees.values())>=0
    assert all(2*(v-14*A)>=Q(e,64)*cost for e,v in ordinary.items())
    assert 2*(M-S)>=cost/64
    # Reuse the existing independent physical Q4 scorer, with only two scalar inputs parameterized.
    path=J/'phase53/price/audit_terminal.py'; spec=spec_from_file_location('price_audit',path)
    mod=module_from_spec(spec);spec.loader.exec_module(mod)
    src=inspect.getsource(mod.audit)
    old="A=Q(w['A']);G=Q(checked(J/'phase50/high/checked.json')['G'])"
    assert src.count(old)==1
    env=dict(mod.__dict__); env.update(auditA=A,auditG=G)
    exec(compile(src.replace(old,"A=auditA;G=auditG"),str(path),'exec'),env)
    audit=env['audit'](J/'phase55/bound/terminal.json')
    assert audit['possible']==163840 and audit['permitted']==268 and audit['denominator_positive']
    assert audit['attaining_hot']==tgt['attaining']
    return dict(physical=phy,A=str(A),Gfloor=str(Gfloor),G=str(G),fees={h:str(x) for h,x in fees.items()},
                intact={k:str(v) for k,v in intact.items()},ordinary={k:str(v) for k,v in ordinary.items()},
                floor_attainers=[r[1:] for r in records if r[0]==224*Gfloor],dp_rows=len(records),
                scorer_sha256=sha256(path.read_bytes()).hexdigest(),terminal=audit)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--save',action='store_true');opt=p.parse_args();t=time.process_time();w=time.monotonic()
    out=json.loads(json.dumps(run()));path=H/'receipt.json'
    usage=resource.getrusage(resource.RUSAGE_SELF);ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost={'cpu':round(time.process_time()-t+ch.ru_utime+ch.ru_stime,3),'wall':round(time.monotonic()-w,3),'peak_kib':max(usage.ru_maxrss,ch.ru_maxrss)}
    if opt.save:path.write_text(json.dumps({'checked':out,'cost':cost},indent=1)+'\n')
    assert json.loads(path.read_bytes())['checked']==out
    print(out['G'],out['A'],out['terminal']['upper'],cost)

