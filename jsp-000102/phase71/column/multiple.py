"""A disjunction of admissible quota vectors in one common hole-mask frame."""
from prove import *
def inputs():
    q=read(D/'charts-249.json.gz')['checked']
    group=read(D/'unmarked.json.gz')['checked'];reg=[]
    ids=[]
    for h,rows in sorted(group.items()):
        quotas=[]
        for idx,p,t in rows:
            ids.append(idx);prev=q[idx];old=int(prev['h'],16)
            assert sorted(p)==list('012345') and t<64
            new=0
            for x in range(64):
                if old>>x&1:new|=1<<sum(((x^t)>>int(j)&1)<<i for i,j in enumerate(p))
            assert new==int(h,16)
            quotas.append(tuple(prev['q'][int(j)] for j in p))
        reg.append((int(h,16),sorted(set(quotas))))
    assert sorted(ids)==list(range(7379))
    return reg
def formula(H,profiles,target=249):
    assert len(profiles) and all(sum(s)==target for s in profiles)
    nv,cs=encode(H,[0]*6)
    losses=[[]for _ in range(6)];n=384;k=0
    for x in range(64):
        for i in range(6):
            if x>>i&1:continue
            y=x^(1<<i);k+=2
            if (H>>x|H>>y)&1:losses[i].extend([1-k,-k])
            else:
                n+=1;losses[i].append(n)
    assert n==nv and k==384
    def tree(seq,limit):
        nonlocal n
        if len(seq)==1:return seq
        k=len(seq)//2;l=tree(seq[:k],limit);r=tree(seq[k:],limit)
        out=list(range(n+1,n+1+min(limit+1,len(seq))));n+=len(out)
        for i in range(len(l)+1):
            for j in range(len(r)+1):
                if 0<i+j<=len(out):cs.append(([-l[i-1]]if i else [])+([-r[j-1]]if j else [])+[out[i+j-1]])
        return out
    selected=list(range(n+1,n+len(profiles)+1));n+=len(profiles);cs.append(selected)
    for d,ls in enumerate(losses):
        loss=[len(ls)-z[d]for z in profiles]
        assert 0<=min(loss)<=max(loss)<len(ls)
        out=tree(ls,max(loss));cs.append([-out[max(loss)]])
        for gate,b in zip(selected,loss):cs.append([-gate,-out[b]])
    return n,cs,selected

def run(a):
    wall=time.monotonic();t=cpu();inp=inputs()
    ids=sorted(range(len(inp)),key=lambda j:(-len(inp[j][1]),j))
    ids=ids[a.start:a.start+a.count]
    file=D/f'group-{a.start}-{len(ids)}.json.gz';reg=[]
    if a.record:from pysat.solvers import Solver
    else:prev=read(file)['checked']
    with tempfile.TemporaryDirectory()as temp:
        root=Path(temp)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',root/'cc'],capture_output=True,check=True)
        for i,idx in enumerate(ids):
            h,profiles=inp[idx];n,c,flags=formula(h,profiles)
            doc=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,row))+' 0\n'for row in c)).encode()
            if a.record:
                with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
                    s.conf_budget(a.budget);answer=s.solve_limited()
                    payload=None
                    if answer:
                        model=s.get_model()
                        k=next(j for j,u in enumerate(flags)if u in model)
                        bits=sum(1<<(k-1)for k in model if 0<k<=384)
                        payload=[k,hex(bits)]
                    if answer is False:payload='\n'.join(s.get_proof())+'\n'
            else:answer,payload=prev[i][-2:]
            if answer is False:
                (root/'f').write_bytes(doc);(root/'p').write_bytes(payload.encode())
                rv=subprocess.run([root/'cc','f','p','-C'],cwd=root,capture_output=True,check=True)
                assert b's VERIFIED'in rv.stdout
            if answer is True:
                k,bits=payload;e=witness(h,profiles[k],int(bits,16))
                print('SAT',idx,hex(h),profiles[k],flush=True)
                if a.record:(D/'q7-300.edges').write_text(''.join('%d %d\n'%a for a in e))
            reg.append([idx,len(profiles),sha(doc),answer,payload])
            if i%80==79:print(i+1,round(cpu()-t,3),flush=True)
    result=dict(checked=reg,cpu_s=round(cpu()-t,3),wall_s=round(time.monotonic()-wall,3),
                peak_kib=max(resource.getrusage(k).ru_maxrss for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if a.record:file.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert reg==prev
    print(collections.Counter(r[-2]for r in reg),result['cpu_s'],file.stat().st_size)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=1055)
    ap.add_argument('--budget',type=int,default=3000);ap.add_argument('--record',action='store_true')
    run(ap.parse_args())

