"""Independent CPU/GPU spot checks or default exact ticket and ledger checks."""
from tickets import *
def data(name):
    return json.loads((D/(name+'.json')).read_text())
def ck(name):
    return data(name)['checked']
def spot(d,ptx,record):
    t=cpu();w=time.monotonic()
    for key in ('scan','play'):
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/(key+'.cpp'),'-o',d/(key+'cpu')],check=True)
    def compare(key,argv,b):
        rec=[]
        for suffix in ('cpu',''):
            proc=subprocess.run([d/(key+suffix),*argv],input=b,capture_output=True,check=True,timeout=90)
            vals=proc.stderr.splitlines()
            if key=='scan':
                stats=[z.split()[:1]+z.split()[3:]for z in vals]
            else:stats=[vals[0],vals[1].split()[2:]]
            rec.append([stats,hashlib.sha256(proc.stdout).hexdigest(),len(proc.stdout)])
        assert rec[0]==rec[1]
        return rec[0][1:]
    profiles=b''.join((d/'inputs').read_bytes().splitlines(True)[-9:])
    result={'near':compare('scan',[d/'25-10',d/'26-10','-1','991','226',ptx[0]],profiles)}
    for j in (0,7):
        ids={0}
        for i,k in ck(f't{j}')['miss']:
            ids.add(i);break
        rows=[]
        with (d/f'v{j}-215.txt').open('rb')as f:
            for i,line in enumerate(f):
                if i in ids:rows.append(line)
                if i==max(ids):break
        assert len(rows)==len(ids)
        result['far'+str(j)]=[sorted(ids),compare('play',[d/f'b{j}',ptx[1]],b''.join(rows))]
    lock(d,'control',result,t,w,record)
def ready():
    def read(p):return json.load(gzip.open(D/(p+'.json.gz')))
    raw=read('tickets');direct=read('refine');subs=read('members')
    assert not (direct.keys()&subs.keys()) and direct.keys()|subs.keys()=={str(i)for i,z in enumerate(raw)if z[-1]is None}
    rows=[]
    for i,r in enumerate(raw):
        a=str(i)
        if a in subs:
            children=subs[a];assert children
            for v in children:
                assert v[0]==r[0] and v[2]==r[2] and v[1][0]==r[1][0] and v[1][13:]==r[1][13:]
                assert all(x&y==x for x,y in zip(r[1][1:13],v[1][1:13]))
            rows.extend(children)
        elif a in direct:rows.append(r[:3]+[direct[a]])
        else:rows.append(r)
    for r in rows:verify(r)
    return rows
def audit(record):
    t=cpu();w=time.monotonic();a,b,v=load();assert v==sorted(v)
    full=analyse(a,b,v)[1]
    assert dict(full)==ck('counts')['placements']
    assert hashlib.sha256(input_text((a,b,v))).hexdigest()==ck('cluster')['inputs'][1]==ck('counts')['input']
    rows=[];items=json.load(gzip.open(D/'tickets.json.gz'))
    ix=0;costs=[data('cluster')]
    for k,q in enumerate(v):
        c=[data(name)for name in [f'v{k}',f'v{k}-215',f'b{k}',f't{k}']];costs+=c
        u,z,f,g=[a['checked']for a in c]
        assert ck('again')[k][3:]==[u['refined'][1],u['output'][1]]
        assert u['refined'][1]==z['summary'][0] and z['summary'][3]==g['rows']
        assert u['output'][0]==64*u['refined'][1]
        assert sum(int(p.split(':')[1]) for p in z['counts'].split())==g['rows']
        assert int(g['head'].split()[0])==f['stats'][3]
        for i,j in g['miss']:
            item=items[ix];ix+=1
            assert item[0]==i and item[1][13:]==list(q)+[37]
            if item[-1] is not None:verify(item)
        rows.append([u['all'],u['refined'][0],u['refined'][1],g['rows'],f['stats'][2],f['stats'][3],
            g['rows']*f['stats'][3],g['exact'],len(g['miss'])])
    assert ix==len(items)
    alt=[data(f'o{k}')for k in range(9)]
    children=json.load(gzip.open(D/'members.json.gz'))
    idx=0;charges=[0]*4
    for k,c in enumerate(alt):
        other=c['checked'];primary=ck(f't{k}')
        assert other['n']==rows[k][3] and other['pairs']==rows[k][5]
        assert other['miss']==[r for j,r in enumerate(primary['miss'])if str(j+idx)in children]
        idx+=len(primary['miss'])
        charges=[a+b for a,b in zip(charges,other['charges'])]
    altcost=dict(cpu_s=round(sum(a['cpu_s']for a in alt),4),wall_s=round(sum(a['wall_s']for a in alt),4),
           rss_kib=max(a['rss_kib']for a in alt))
    resource_totals=dict(cpu_s=round(sum(a['cpu_s']for a in costs),4),wall_s=round(sum(a['wall_s']for a in costs),4),
           rss_kib=max(a['rss_kib']for a in costs))
    lock(None,'audit',dict(rows=rows,totals=list(map(sum,zip(*rows))),records=len(ready()),alternate=charges,files={z:stamp(D/(z+'.json.gz'))for z in ('tickets','refine','members')}),
        t,w,record,production=resource_totals,alternate=altcost)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--sample',type=Path)
    p.add_argument('--ptxs',nargs=2,type=Path)
    p.add_argument('--record',action='store_true')
    o=p.parse_args()
    if o.sample:spot(o.sample,o.ptxs,o.record)
    else:audit(o.record)



