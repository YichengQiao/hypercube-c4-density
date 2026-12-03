"""Reconcile each physical orbit and independently verify all four archives' contents."""
from common import *
from zipfile import ZipFile
PARTS=[(0,0,40,2,12000,None),(0,40,90,2,12000,None),(0,90,141,2,12000,None),(0,0,1,4,40000,'cert-0-90-141-2-12000')]
def name(p):
    g,l,h,t,b,prev=p
    return f'cert-{g}-{l}-{h}-{t}-{b}'+('-next' if prev else '')
def run(save):
    t=cost();rows=front();orig={j:(h,n,g) for j,h,n,g in rows};closed=set();issued=[];external=[]
    holds=[r for r in rows if r[-1]==0]
    for part in PARTS:
        g,lo,hi,tol,b,prev=part;n1=name(part);fn=HERE/(n1+'.json');rec=json.loads(fn.read_bytes())['checked']
        inputs=holds if not prev else [r for r in holds if r[0] in json.loads((HERE/(prev+'.json')).read_bytes())['checked']['unresolved']]
        assert inputs[lo:hi]==[(j,int(hs,16),weight,g) for j,hs,weight,nv,nc,sha,proof in rec['rows']]
        digest=hashlib.sha256((HERE/(n1+'.zip')).read_bytes()).hexdigest()
        with ZipFile(HERE/(n1+'.zip')) as archive:
            good={j for j,hs,n,nv,nc,sha,proof in rec['rows'] if proof is not None}
            assert set(archive.namelist())=={f'{j}.gz' for j in good} and len(archive.namelist())==len(good) and not(good&closed)
            for j,hs,n,nv,nc,sha,proof in rec['rows']:
                if proof:
                    raw=archive.read(f'{j}.gz');assert [len(raw),hashlib.sha256(raw).hexdigest()]==proof
            closed|=good
        issued.append([n1,len(inputs[lo:hi]),len(good),digest,rec['proof_bytes']])
    assert closed=={r[0] for r in holds}
    todo=[r for r in rows if r[0] not in closed];raw=''.join(f'1 {j} {h:016x} {n} {g}\n' for j,h,n,g in todo).encode()
    path=HERE/'remaining.txt.gz'
    if save:path.write_bytes(gzip.compress(raw,mtime=0))
    else:assert gzip.decompress(path.read_bytes())==raw
    stats=[]
    for g in range(5):
        rr=[r for r in todo if r[-1]==g];stats.append([g,len(rr),sum(r[2] for r in rr)])
    value=dict(inputs=len(rows),input_labels=sum(r[2] for r in rows),closed=len(closed),closed_labels=sum(orig[j][1] for j in closed),
        remaining=len(todo),remaining_labels=sum(r[2] for r in todo),by_slack=stats,parts=issued,remaining_sha256=hashlib.sha256(raw).hexdigest())
    assert (value['closed'],value['closed_labels'],value['remaining'],value['remaining_labels'])==(141,279,1866,3709)
    commit('summary',value,t,save);print(value,meter(t),flush=True)
if __name__=='__main__':run('--record' in sys.argv)
