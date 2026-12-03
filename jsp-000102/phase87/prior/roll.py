from start import *
from itertools import islice
B=16384
def body(t,r,k):
    q=solve(t,b''.join(r))
    todo=q['checked'][3]; left=[]
    if todo:
        data=''.join(f'{i} {len(ms)} '+r[i].decode().strip()+' '+' '.join(map(str,ms))+'\n'for i,ms in todo).encode()
        y=sp.check_output([t/'field','1','48'],input=data)
        for (i,ms),line in zip(todo,y.splitlines(),strict=True):
            j,n,node,*keep=map(int,line.split())
            assert j==i and n==len(ms) and set(keep)<=set(ms)
            left.append([k+i,list(map(int,r[i].split())),ms,node,keep])
    return [k,len(r),q['checked'],left]
def roll(t,a,limit=0):
    st=geo.cpu()
    W=t/f'w{a}.txt'
    ref=json.loads((HERE/f'geo{a}.json').read_bytes())['checked']
    assert digest(W.read_bytes())==ref[-1]
    count=ref[2][-1];print('input',count,flush=True)
    out=HERE/f'check{a}.gz'
    parts=[];tail=[]
    if '--resume'in sys.argv and out.exists():
        old=json.load(gzip.open(out));parts,tail=old['checked']
    else:old=dict(cpu=0,rss=0)
    with W.open('rb')as f:
        for k in range(0,count,B):
            r=list(islice(f,B));assert len(r)==min(count-k,B)
            if k//B<len(parts):continue
            result=body(t,r,k);parts.append(result)
            tail.extend(row for row in result[-1]if row[-1])
            if k%(8*B)==0:print(k,len(tail),geo.cpu()-st,flush=True)
            if limit and geo.cpu()-st>limit:break
    q=dict(checked=[parts,tail],cpu=old['cpu']+geo.cpu()-st,rss=max(old['rss'],resource.getrusage(-1).ru_maxrss))
    print(sum(r[1]for r in parts),len(tail),q['cpu'],flush=True)
    if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(q).encode(),mtime=0))
    else:assert json.load(gzip.open(out))['checked']==q['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    x=sys.argv;limit=float(x[x.index('--limit')+1]) if '--limit'in x else 0
    roll(Path(x[1]),int(x[2]),limit)
