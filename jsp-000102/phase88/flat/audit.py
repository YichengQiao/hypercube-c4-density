"""Inspect all recorded blocks or regenerate sample roles and every deep query."""
from replay import *
def domain(m):
    return range(16 if m==4 else 18, min(6*m,32)+1,2)
def summary():
    results=[];retries=[]
    for m in range(4,8):
        ns=[0]*7;costs=[0,0];peak=0
        for a in domain(m):
            z=json.load(gzip.open(P/f'm{m}a{a}p1.gz'))
            (seed,trace,phys,seal),parts,tail=z['checked']
            assert not tail and seed[0]==seed[1] and trace[-1]==phys[0]==phys[1]>=phys[2]
            costs[0]+=z['geo_cpu_s'];costs[1]+=z['worker_cpu_s']
            peak=max(peak,z['rss_kib'])
            rows=0
            for x,n,h,last in parts:
                assert rows==x and n==min(roll.B,phys[0]-x) and n>0
                assert 0<=h[0]<=n and h[0]<=h[1]
                assert h[3]==[[i-x,ms]for i,w,ms,nodes,left in last]
                for i,w,ms,nodes,left in last:
                    assert x<=i<x+n and len(set(w))==len(w)==15 and nodes>0
                    assert len(set(ms))==len(ms)>0 and not left
                    retries.append((m,a,i,w,ms,nodes))
                    ns[5]+=len(ms)
                ns[4]+=len(last);rows+=n
                for i,k in enumerate(h[:3]):ns[1+i]+=k
            assert rows==phys[0];ns[0]+=rows;ns[6]+=phys[2]
        row=dict(split=m,charts=ns[0],rows_to_field=ns[1],roles_to_field=ns[2],
                 first_nodes=ns[3],retry_rows=ns[4],retry_roles=ns[5],degree_four=ns[6])
        print(row,'CPU',costs,'peak KiB',peak,flush=True)
        results.append(row)
    return results,retries
def check(t,retries):
    s=[]
    for m,a,h in [(4,22,1),(5,26,1),(6,26,151),(7,28,193)]:
        work(t,m,a,h,False)
        s.append((t/f'm{m}a{a}p{h}').read_bytes())
    data=b''.join(s)
    def check_roles(raw):
        rr=[sp.check_output([t/program,'roles'],input=raw)
            for program in ['reference','switch','fast']]
        assert rr[0]==rr[1]==rr[2]
        return rr[0]
    controls=check_roles(data)
    raw=''.join(' '.join(map(str,w))+'\n'for m,a,i,w,ms,nd in retries).encode()
    r=check_roles(raw)
    lines=[]
    for j,(line,(m,a,i,w,ms,nd))in enumerate(zip(r.splitlines(),retries,strict=True)):
        i0,n,*v=map(int,line.split())
        assert i0==j and w==v[:15] and len(v)==15+n and set(ms)<=set(v[15:])
        lines.append(' '.join(map(str,[j,len(ms),*w,*ms]))+'\n')
    payload=''.join(lines).encode()
    out=sp.check_output([t/'field','1','48'],input=payload)
    for j,(line,(m,a,i,w,ms,nd))in enumerate(zip(out.splitlines(),retries,strict=True)):
        assert list(map(int,line.split()))==[j,len(ms),nd]
    return dict(control_charts=data.count(b'\n'),control_words=sha(data),
                control_roles=sha(controls),retry_charts=len(retries),retry_roles=sha(r),
                final_input=sha(payload),final_output=sha(out))
if __name__=='__main__':
    if not __debug__:raise ValueError()
    start=cpu()
    path=P/'audit.json'
    sums,retries=summary()
    if '--summary'in sys.argv:
        assert sums==json.loads(path.read_bytes())['checked']['totals']
    else:
        with tempfile.TemporaryDirectory()as tmp:
            t=Path(tmp);build(t);z=check(t,retries)
        ans=dict(checked=dict(totals=sums,recheck=z),cpu_s=cpu()-start)
        if '--record'in sys.argv:path.write_text(json.dumps(ans,indent=2)+'\n')
        else:assert ans['checked']==json.loads(path.read_bytes())['checked']
        print(z)
    print('CPU',cpu()-start)
