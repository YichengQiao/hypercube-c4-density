from run import *
import fast
head=b'44 44 44 42 42 47\n'
def bank(d,b):
    t=cpu();w=time.monotonic()
    fast.build(d,b)
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(b),str(D/'opposite.cpp'),'-o',str(d/'opp')],check=True)
    z=subprocess.run([d/'opp',d/'bank',d/'narrow'],input=head,capture_output=True,check=True)
    near.save_file('opposite',dict(source=sha(d/'bank'),counts=list(map(int,z.stdout.split())),sha=sha(d/'narrow')),t,w)
def run(d,b):
    import itertools
    name=d/'cases11'
    assert sha(name)==json.loads((D/'group11.json').read_text())['checked']['sha']
    assert sha(d/'narrow')==json.loads((D/'opposite.json').read_text())['checked']['sha']
    start=int(os.environ.get('SHARD_START',0));limit=int(os.environ.get('SECONDS_CAP',2700));batch=40107
    spent=0
    with name.open('rb') as f:
        for k in range(20):
            buf=head+b''.join(itertools.islice(f,batch))
            if k<start:continue
            t=cpu();w=time.monotonic()
            path=d/f'sweep{k}.out'
            with path.open('wb')as s:
                z=subprocess.run([d/'transpose',d/'narrow','64',b/'f.ptx'],input=buf,stdout=s,stderr=subprocess.PIPE,timeout=limit-spent,check=True)
            secs=time.monotonic()-w;spent+=secs
            lines=z.stderr.decode().strip().splitlines()
            n=int(lines.pop().split()[0])
            assert n==buf.count(b'\n')-1 and n==min(batch,802123-k*batch)
            rows=[list(map(int,x.split()))for x in path.open()]
            assert len(rows)==n and all(a[0]==i and len(a)==11 for i,a in enumerate(rows))
            fails=[i for i,a in enumerate(rows)if a[-1]]
            assert len(lines)==2*sum(a[-1]for a in rows)
            files=sorted((i,j)for i,j in zip(lines[1::2],lines[::2]))
            y=dict(output=sha(path),offset=k*batch,size=n,totals=list(map(sum,zip(*rows)))[1:],fails=fails,tickets=[list(q) for q in files])
            near.save_file(f'sweep{k}',y,t,w)
            print(k,'elapsed',round(spent,2),'pass-wall',round(secs,2),'misses',len(fails),flush=True)
            if spent+secs>limit:break
        else:assert not f.read(1)
if __name__=='__main__':
    d,b=map(Path,sys.argv[1:3])
    if '--bank'in sys.argv:bank(d,b)
    else:run(d,b)
