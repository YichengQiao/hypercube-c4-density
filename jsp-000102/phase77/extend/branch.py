"""Branch on actual edge or crossing positions. Only discovery uses HiGHS."""
from radius import *
import gzip
def objective():
    return [0]*448+[-1 if i in T else 1 for i in range(128)]
def matrix(k):
    rows=list(system())
    if k>=0:
        for d in range(8):
            region=list(range(64*d,64*d+64)) if d<7 else list(range(448,576))
            want=85+3*(k==d)-sum(i//64==d for i in H)
            rows.extend([(region,want),(region,-want)])
    return rows

def branch(k,goal,limit):
    sys.path.insert(0,str(D.parents[1]/"phase33/transfer/.solver"))
    import highspy as hp
    c=objective();rows=matrix(k)
    s=hp.Highs();s.setOptionValue("threads",1);s.setOptionValue("output_flag",False)
    n=len(c);s.addVars(n,[0.]*n,[1.]*n);s.changeColsCost(n,list(range(n)),c)
    for v,b in rows:s.addRow(-hp.kHighsInf,b,len(v),v,[1 if b>=0 else -1]*len(v))
    nodes=0
    def go():
        nonlocal nodes
        nodes+=1
        s.run()
        v=s.getSolution()
        P=[[i,w] for i,y in enumerate(v.row_dual) if (w:=round(-y*B))>0]
        low=checked(rows,c,P)
        if low>B*goal or nodes>limit:return [low,P]
        ix=min(range(n),key=lambda x: abs(v.col_value[x]-.5)+.18*(x<448))
        if abs(v.col_value[ix]-.5)>.499999:return [low,P]
        sub=[]
        for b in (0,-1):
            h=len(rows)
            s.addRow(-hp.kHighsInf,b,1,[ix],[1 if b==0 else -1])
            rows.append(([ix],b))
            res=go()
            rows.pop();s.deleteRows(1,[h]);sub.append(res)
        down=min(a[0] for a in sub)
        return [down,ix,*sub] if down>low else [low,P]
    res=go()
    return res,nodes

def replay(k,tree):
    c=objective()
    rows=matrix(k)
    def walk(a):
        low=a[0]
        if len(a)==2:
            assert checked(rows,c,a[1])==low
            return low,1
        _,ix,z,u=a
        assert type(ix)==int and 0<=ix<len(c)
        rows.append(([ix],0));l,j=walk(z)
        rows[-1]=([ix],-1);r,q=walk(u);rows.pop()
        assert low==min(l,r)
        return low,j+q
    low,leaves=walk(tree)
    distance=(low+B-1)//B
    if k>=0:distance+=(distance-(85+3*(k==7)))%2
    return dict(k=k,leaves=leaves,lower=low,distance=distance)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    start=time.process_time()
    if len(sys.argv)>1:
        k,goal,limit=map(int,sys.argv[1:])
        a,N=branch(k,goal,limit)
        print(N,replay(k,a),time.process_time()-start,flush=True)
        if a[0]>goal*B:
            (D/f'case{k}.json.gz').write_bytes(gzip.compress(json.dumps(a,separators=(',',':')).encode(),mtime=0))
    else:
        print(json.dumps(dict(verified=[replay(k,json.loads(gzip.decompress((D/f'case{k}.json.gz').read_bytes())))
              for k in range(-1,8)],cpu_seconds=time.process_time()-start),indent=2))
