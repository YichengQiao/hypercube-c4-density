"""Quick receipt consistency checks. Does not rerun any matching search."""
from inspect75 import *
def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
def run():
    t=time.process_time()
    rows=read(N/'physical.json')['checked']
    raw=gzip.decompress((N/'near.txt.gz').read_bytes())
    assert sha(raw)==rows['full']==rows['saturated_sha']
    quota=collections.Counter(tuple(map(int,line.split()[-6:]))for line in raw.splitlines())
    assert sum(quota.values())==rows['saturated']==rows['orbits']==rows['raw']==613
    mass=collections.Counter()
    for split,q,free,aut,even,n in rows['stats']:
        assert free==0 and aut==1
        mass[split,*q]+=7680**2*n
    assert mass=={tuple(r[:-1]):r[-1] for r in read(N/'cross.json')['checked']['rows']}
    bank=read(N/'domain.json.gz')['checked'];ck={};costs={}
    for k,a in bank.items():
        assert [(tuple(s['q']),s['n'])for s in a['shapes']]==sorted(quota.items())
        total=[0]*4;log=[[],[]]
        for i,s in enumerate(a['shapes']):
            tag=k+str(i);n=s['s']
            result=None
            for j,pre in enumerate(['','alt-']):
                obj=read(N/f'{pre}{tag}-0-{n}.json.gz');log[j].append(obj)
                v=obj['checked'];rr=v['rows']
                assert v['begin']==0 and v['end']==len(rr)==n and not v['open']
                for r,(u,w) in enumerate(s['pop']):
                    z=rr[r]
                    assert z[:5]==[r,s['n'],u,w,2*s['n']*u] and z[7]==2*s['n']*w
                    assert z[13]>=z[14]>=z[15]>=0 and z[16:]==[0,0,0]
                assert list(map(sum,zip(*rr)))[4:]==v['totals']
                if result is not None:assert [x[14:] for x in result]==[x[14:] for x in rr]
                result=rr
            total[0]+=n
            for j,col in enumerate([14,15,16]):total[j+1]+=sum(r[col]for r in result)
        ck[k]=total
        costs[k]=[dict(cpu_s=sum(o['cpu_s']for o in x),wall_s=sum(o['wall_s']for o in x),peak_kib=max(o['peak_kib']for o in x))for x in log]
    assert ck=={'b':[802,14101793,755972,0],'m':[507,15968378,955342,0]}
    obj=dict(checked=ck,reported_costs=costs,cpu_s=time.process_time()-t)
    f=N/'ledger.json'
    if '--record'in sys.argv:f.write_text(json.dumps(obj,indent=1)+'\n')
    assert read(f)['checked']==ck
    print(obj)
if __name__=='__main__':run()
