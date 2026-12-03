"""Integrity and stream linkage checks. Does not rerun the native enumerations."""
from low.compare import read,D as L
import hashlib
D=L.parent
def raw(p):return read(D/p)
def ck(p):return raw(p+'.json')['checked']
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    pins=raw('release-files.json')
    for p,h in pins.items():assert digest(D/p)==h,p
    assert len(pins)>200
    build=raw('lean-clean.json')
    from clean74 import NAMES
    from last74 import EXTRA
    for s in NAMES+EXTRA:
        mod=s.rsplit('/',1)[-1]
        assert build['modules'][mod]['sha']==pins[s+'.lean']
    assert len(build['modules'])==145
    for row in build['modules'].values():
        assert not row['exit_code'] and 'sorryAx' not in str(row['axioms'])
    assert len(raw('checks.json'))==11
    for item in raw('checks.json'):
        assert not item['exit_code'] and digest(D.parent/item['command'][0])==item['script_sha256']
    print('sha256 entries',len(pins),'Lean CPU seconds',build['cpu_s'])
def joins():
    rest=raw('far/rest.json')
    files=ck('equality/add')['files']
    assert rest['n']==37 and rest['aux']==files['exact'][1]
    high=0
    for tag,source,n,miss in [('tri129',ck('near129/join3')['sha'],31673,0),
        ('keep129',ck('near129/keep1')['sha'],295580,0),
        ('left74',files['core'][1],141216,2),('fix',rest['sha'],37,0)]:
        val=raw('far/'+tag+'.json');high+=val['cpu_s']
        v=val['checked'];assert v['source']==source
        assert sum(x['n'] for x in v['rows'].values())==n
        assert sum(x['totals'][-1]for x in v['rows'].values())==miss
    comp=raw('low/comparison.json');assert sum(r[0]for r in comp.values())==8511031
    jobs=[('both',ck('both/group12')['cores'][1],387677,7),('lift',ck('lift128/fit')['cores'][1],168829,1)]
    low=0
    for s,v in comp.items():
        t='c'+s;far=ck('marked128/far'+t+'-13')
        assert v[3]==far['sha'] and v[1]==far['sums'] and not far['missing']
        assert v[2]==raw('low/'+t+'.json.gz')['checked']['rows'][s]['sha']
        jobs.append((t,far['input'],v[0],0))
    for t,src,n,miss in jobs:
        r=raw('low/'+t+'.json.gz');low+=r['cpu_s']
        v=r['checked'];rs=v['rows'].values()
        assert v['step']==1 and v['loss']==[0,250] and v['source']==src
        assert sum(x['n']for x in rs)==n
        assert sum(x['stats'][-1]for x in rs)==miss==len(raw('low/'+t+'-tails.json.gz'))
    sp=ck('low/bank');assert len(sp)==9
    for i,h,(all_,_,_,_,n,m)in sp:
        v=ck('high130/b'+str(i))
        assert h==v['output'][1] and [n,all_,m]==v['stats'][1:4]
    assert sum(q[-1][-1]for q in sp)==1324928
    assert ck('high130/audit')['records']==327
    print('primary dense far host CPU seconds',round(high,2),round(low,2))
if __name__=='__main__':verify();joins()
