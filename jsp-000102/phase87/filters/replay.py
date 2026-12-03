"""Nested five-edit shoreline coverage at 57 defects."""
from small import *
import sample,pilot,classic,grid
def summary():
    a=json.loads((P/'small.json').read_bytes())['checked']
    b=json.loads((P/'classic.json').read_bytes())['checked']
    assert set(a)==set(b)=={'24','26','28','30'}
    for i in a:
        q=a[i];assert q[5]==q[4][3]==b[i][0][3]==b[i][1]==[]
        print(i,q[2][-1],q[4][:3],b[i][0][:3])
    g=json.load(gzip.open(P/'grid.gz'));head,parts,tail=g['checked']
    t=[];s=[0]*6
    for k,n,q,left in parts:
        assert s[0]==k and 0<n<=8192 and 0<=q[0]<=n
        assert [[i-k,ms]for i,w,ms,node,keep in left]==q[3]
        for i,w,ms,node,keep in left:
            assert k<=i<k+n and len(w)==len(set(w))==15 and set(keep)<=set(ms)
            if keep:t.append([i,w,ms,node,keep])
        for j,z in enumerate([n,*q[:3],sum(len(x[2])for x in left),sum(x[3]for x in left)]):s[j]+=z
    assert s[0]==head[2][-1]==909272 and tail==t
    print('22',s,'open',len(tail),g['cpu'])
    return tail
def main():
    if not __debug__ or sys.argv[1:]not in ([],['--summary'],['--small'],['--classic'],['--pilot'],['--grid']):raise SystemExit(2)
    mode=sys.argv[-1] if len(sys.argv)>1 else ''
    tail=summary()
    assert not tail
    if mode=='--summary':return
    with tempfile.TemporaryDirectory()as tmp:
        t=Path(tmp)
        if mode=='--classic':classic.classic(t)
        if mode=='--pilot':sample.make(t);pilot.pilot(t)
        if not mode or mode=='--small':small(t)
        if not mode or mode=='--grid':grid.grid(t)
if __name__=='__main__':main()
