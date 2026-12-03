"""Pointed physical refutations for the thirteen-hole problem."""
from scan import *
import collections,sys
sys.path.insert(0,str(J/'phase68/next12'))
from labelled import encode
def cases(N):
    packetfile=D/f'rows-{N}.json.gz';p=read(packetfile)
    rows=[r for g in p['checked']['groups'].values()for r in g['rows']]
    u=read(D/f'quota-{N}.json.gz')['checked'];assert u['input_sha']==sha(packetfile.read_bytes())
    # Normalize and identify signed permutations in physical coordinates.
    def transform(a,p):return sum(((a>>p[i])&1)<<i for i in range(6))
    def points(h):return [x for x in range(64)if h>>x&1]
    by=collections.defaultdict(dict)
    for i in u['ids']:
        h,*q=rows[i];p=sorted(range(6),key=lambda a:q[a])
        w=sum(1<<transform(a,p)for a in points(int(h,16)))
        by[tuple(sorted(q))].setdefault(w,[]).append([i,p])
    out=[]
    for q,avail in sorted(by.items()):
        perm=[p for p in itertools.permutations(range(6))if tuple(q[k]for k in p)==q]
        while avail:
            h=min(avail);isom=[]
            for p in perm:
                sites=[transform(x,p)for x in points(h)]
                for shift in range(64):
                    m=sum(1<<(x^shift)for x in sites)
                    for ix,r in avail.pop(m,[]):
                        order=[p[r.index(d)]for d in range(6)]
                        tr=sum(((shift>>k)&1)<<r[k]for k in range(6))
                        h0,*q0=rows[ix]
                        assert [q[j]for j in order]==q0
                        assert {transform(x,order)^tr for x in points(h)}==set(points(int(h0,16)))
                        isom.append([ix,order,tr])
            out.append(dict(q=list(q),h=hex(h),isom=isom))
    assert sorted(row[0]for chart in out for row in chart['isom'])==u['ids']
    return out
def witness(h,q,bits):
    edges=[(x+s,x+s+(1<<j))for x in range(64)for j in range(6)if not x>>j&1 for s in (0,64)]
    chosen={e for k,e in enumerate(edges)if bits>>k&1}
    for j in range(6):
        hits=sorted((a,b)for a,b in chosen if b-a==1<<j)
        assert len(hits)>=q[j]
        chosen.difference_update(hits[q[j]:])
    chosen.update((x,x+64)for x in range(64)if not h>>x&1)
    assert len(chosen)==51+sum(q)
    ns=[set()for _ in range(128)]
    for x,y in chosen:ns[x].add(y);ns[y].add(x)
    assert all(len(ns[x]&ns[y])<=1 for x in range(128)for y in range(x))
    return sorted(chosen)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('N',type=int);ap.add_argument('--record',action='store_true');ap.add_argument('--count',action='store_true')
    ap.add_argument('--marked',action='store_true',help='test 249 with a 40-edge direction splitting the holes 5+8')
    a=ap.parse_args();wall=time.monotonic();ts=cpu()
    if a.marked:
        assert a.N==249
        reg=[]
        for i,r in enumerate(read(D/'charts-249.json.gz')['checked']):
            pts=[v for v in range(64)if int(r['h'],16)>>v&1]
            if any(sum(x>>j&1 for x in pts)in(5,8)and s==40 for j,s in enumerate(r['q'])):
                reg.append(dict(id=i,**r))
        assert len(reg)==58
    else:reg=cases(a.N)
    print('charts',len(reg),'CPU',round(cpu()-ts,3),flush=True)
    if a.count:return
    path=D/('marked.json.gz'if a.marked else f'proofs-{a.N}.json.gz')
    if a.record:from pysat.solvers import Solver
    else:prior=read(path)['checked']
    with tempfile.TemporaryDirectory()as d:
        d=Path(d)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'cc'],check=True,capture_output=True)
        for i,r in enumerate(reg):
            h=int(r['h'],16);n,cs=encode(h,r['q'])
            form=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,w))+' 0\n'for w in cs)).encode()
            if a.record:
                payload=None
                for name in ('cadical195','glucose4'):
                    with Solver(name=name,bootstrap_with=cs,with_proof=True)as so:
                        so.conf_budget(8000);ans=so.solve_limited()
                        if ans is None:continue
                        if ans:payload=hex(sum(1<<(k-1)for k in so.get_model()if 0<k<=384))
                        else:payload='\n'.join(so.get_proof())+'\n'
                        break
            else:ans,payload=prior[i]['answer'],prior[i]['payload']
            r.update(answer=ans,payload=payload,sha=sha(form))
            if ans is False:
                (d/'f').write_bytes(form);(d/'p').write_bytes(payload.encode())
                v=subprocess.run([d/'cc','f','p','-C'],cwd=d,check=True,capture_output=True)
                assert b's VERIFIED'in v.stdout
            elif ans:
                e=witness(h,r['q'],int(payload,16))
                print('SAT',i,h,r['q'],flush=True)
            if i%80==79:print('ran',i+1,round(cpu()-ts,3),flush=True)
    result=dict(checked=reg,cpu_s=round(cpu()-ts,3),wall_s=round(time.monotonic()-wall,3),
                peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if a.record:path.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert prior==reg
    print(collections.Counter(r['answer']for r in reg),result['cpu_s'])
if __name__=='__main__':main()

