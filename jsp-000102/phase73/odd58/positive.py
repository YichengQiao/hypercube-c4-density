"""Synthetic positive control for the packing rules; near squares deliberately unconstrained."""
from run import *
sys.path.insert(0,str(D.parent/'near246'))
from screen import construct
from random import Random
def board():
    def slots(d):
        y=1<<d
        return [(a,a+y)for a in range(64)if not a&y]
    def read(edge,d,mask):
        x,y=edge
        z=y if x.bit_count()%2 else x
        return (mask>>(z//2))&1
    sig=json.loads(gzip.decompress((D.parent/'near246/sig13000000.json.gz').read_bytes()))['checked']
    for v in sig:
        if not v[8]:continue
        B=[v[9:15],v[15:]]
        q=[85-x.bit_count()-y.bit_count()for x,y in zip(*B)]
        if min(q)==37 and all(x%2 for x in q):break
    else:raise ValueError('input')
    z=construct(v);Z={x for x in range(64)if z>>x&1}
    rng=Random(1);hole=set(rng.sample(sorted(Z),13))
    # Ensure that at least one joining edge is missing at every common heavy site.
    both=sorted(Z-hole);rng.shuffle(both)
    M=[set(both[:12]),set(both[12:])]
    for i,t in enumerate(M):
        t.update(rng.sample(sorted(set(range(64))-t),9+i))
    assert len(M[0])+len(M[1])==43 and not Z-hole-M[0]-M[1]
    C=[[0]*6 for _ in range(2)]
    for d in range(6):
        allow=[(j,k)for j in range(2)for k,e in enumerate(slots(d))
               if (M[j]&set(e)) or not read(e,d,B[j][d])]
        for j,k in rng.sample(allow,min(q[d],len(allow))): C[j][d]|=1<<k
    row=[sum(1<<x for x in hole),*C[0],*C[1],*q]
    return dict(row=row,z=z,missing=[sorted(t)for t in M],far=B)
def main(o):
    start=cpu();p=o.work;c=board();values=[]
    inp=(' '.join(map(str,c['row']))+'\n').encode()
    for name,kernel in [('judge','path.ptx'),('other','check.ptx')]:
        if name=='other' and not o.both:break
        cmd=[p/name,p/'bank','1',o.ptx/kernel if o.ptx else 'cpu']
        ans=list(map(int,subprocess.check_output(cmd,input=inp,timeout=25).split()))
        assert ans[0]==0 and ans[-1]>=1
        values.append(ans[-3:])
    if len(values)==2: assert values[0][:2]==values[1][:2]
    ck=dict(board=c,primary=values[0])
    dest=D/'positive.json'
    if o.record:dest.write_text(json.dumps(dict(checked=ck,both=values,cpu_s=cpu()-start),indent=2)+'\n')
    else:
        obj=json.loads(dest.read_text());assert ck==obj['checked'] and obj['both'][:len(values)]==values
    print('positive',values,cpu()-start)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('work',type=Path);a.add_argument('--both',action='store_true');a.add_argument('--ptx',type=Path)
    a.add_argument('--record',action='store_true');main(a.parse_args())
