"""Default is an inventory check. --geometry or --full recomputes the stages."""
from quotas import *
def read(f):
    b=(D/f).read_bytes()
    return json.loads(gzip.decompress(b) if f.endswith('.gz') else b)['checked']
def ledger():
    assert len(possible())==6
    emit=read('emit1.json')
    N=emit['totals'][10];pairs,loose=emit['totals'][6:8]
    assert [N,pairs,loose]==[2439606,13314058,155202]
    assert read('feed.json')['results'][0]==[N,pairs]
    assert read('guard.json.gz')['details'][0]==f'{N} {pairs-loose}'
    b=read('bins.json.gz')['details']; assert b[-4]==f'{N} {loose}'
    ids=set();offset=total=0;last=-1
    for line in b[:-4]:
        i,count,start,n=map(int,line.split())
        assert last<i<N and start==offset and n in [3,10] and count>0
        ids.add(i);last=i;offset+=n;total+=count
    assert (len(ids),total,offset)==(12586,loose,114716)
    expected=[(2427020,286107334,1871814,0),(114716,30490583,183386,0)]
    import itertools
    for tag,cases,chunk,n,ref in [('tight',(i for i in range(N) if i not in ids),160000,16,expected[0]),
                                  ('wood',iter(range(offset)),30000,4,expected[1])]:
        cols=[]
        for k in range(n):
            batch=list(itertools.islice(cases,chunk))
            v=read(f'{tag}{k+1:02d}.json')
            assert (v['first'],v['last'],v['rows'])==(batch[0],batch[-1],len(batch))
            assert not v['miss'] and not v['sums'][2]
            cols.append([len(batch)]+v['sums'])
        assert not list(cases) and tuple(map(sum,zip(*cols)))==ref
        print(tag,*ref,flush=True)
def main(o):
    ledger()
    if not (o.geometry or o.full):return
    with tempfile.TemporaryDirectory()as temp:
        p=Path(temp)
        def call(f,*args):
            cmd=[sys.executable,'-B',str(D/f),*map(str,args)]
            print(*cmd,flush=True);subprocess.run(cmd,check=True)
        call('emit.py','--work',p)
        call('feed.py',p/'out','--work',p,'--export',p/'all')
        call('slack.py',p,'--code','forest','--name','bins','--limit','5')
        call('slack.py',p,'--code','guard','--name','guard')
        if not o.full:return
        for f,exe,k in [('bucket.py','judge','path.ptx'),('alternate.py','other','check.ptx')]:
            if exe=='other' and not o.both:break
            cuda=['--include',o.include] if o.ptx else ['--cpu']
            call(f,p,*cuda)
            device=['--kernel',o.ptx/k] if o.ptx else []
            for args in [[],['--use','all','--input','bins-rows','--stem','wood','--chunk','30000','--batch','112']]:
                call('survey.py',p,'--exe',exe,'--cap',o.cap,*device,*args)
        call('positive.py',p,*(['--ptx',o.ptx] if o.ptx else []),*(['--both'] if o.both else []))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--geometry',action='store_true')
    a.add_argument('--full',action='store_true')
    a.add_argument('--both',action='store_true')
    a.add_argument('--ptx',type=Path)
    a.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    a.add_argument('--cap',type=int,default=3600)
    main(a.parse_args())
