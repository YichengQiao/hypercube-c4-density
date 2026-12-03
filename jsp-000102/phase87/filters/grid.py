"""Complete a=22 only. Keep every field survivor, even at the second limit."""
from small import *
import resource
def grid(t):
    st=geo.cpu();build(t);mk(t);fieldmake(t)
    a=22
    src=sp.check_output([t/'u','10',str(30-(52-a)//2)],stderr=sp.DEVNULL)
    p=sp.run([t/'g','5',str(a),'0'],input=src,capture_output=True,check=True)
    trace=list(map(int,p.stderr.split()));rows=p.stdout.splitlines(True)
    assert len(rows)==trace[-1]
    head=[len(src.splitlines()),digest(src),trace,digest(p.stdout)]
    print(head,geo.cpu()-st,flush=True)
    parts=[];tail=[]
    for k in range(0,len(rows),8192):
        r=rows[k:k+8192];q=solve(t,b''.join(r))
        todo=q['checked'][3]; left=[]
        if todo:
            data=''.join(f'{i} {len(ms)} '+r[i].decode().strip()+' '+' '.join(map(str,ms))+'\n'for i,ms in todo).encode()
            y=sp.check_output([t/'field','1','48'],input=data)
            for (i,ms),line in zip(todo,y.splitlines(),strict=True):
                j,n,node,*keep=map(int,line.split())
                assert j==i and n==len(ms) and set(keep)<=set(ms)
                left.append([k+i,list(map(int,r[i].split())),ms,node,keep])
                if keep:tail.append(left[-1])
        parts.append([k,len(r),q['checked'],left])
        if k%65536==0:print(k,len(tail),geo.cpu()-st,flush=True)
        if '--record'in sys.argv and geo.cpu()-st>230:break
    data=dict(checked=[head,parts,tail],cpu=geo.cpu()-st,rss=resource.getrusage(-1).ru_maxrss)
    f=P/'grid.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
    else:assert data['checked']==json.load(gzip.open(f))['checked']
    print(len(rows),sum(r[1]for r in parts),len(tail),data['cpu'],data['rss'])
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:grid(Path(tmp))
