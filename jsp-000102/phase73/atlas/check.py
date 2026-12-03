"""Check all physical representatives and count single-edge extensions."""
from pathlib import Path
import gzip,hashlib,json,subprocess,sys,tempfile,collections,resource,time
D=Path(__file__).resolve().parent
J=D.parents[1]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
def check():
    t=cpu()
    h=collections.Counter()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'health'
        subprocess.run(['g++','-march=native','-O3','-std=c++20',D/'health.cpp','-o',exe],check=True)
        allrows=[]
        for k in range(18,22):
            raw=gzip.decompress((D/f'u{k}.gz').read_bytes())
            rec=json.loads((D.parent/(f'sixwide/{k}.json' if k<21 else 'six21/merge.json')).read_bytes())['checked']
            assert hashlib.sha256(raw).hexdigest()==rec['output_hash' if k<21 else 'packed_sha']
            a=subprocess.check_output([exe],input=raw).splitlines()
            r=[list(map(int,b.split()))for b in a]
            assert all(line[0]==k for line in r)
            assert sum(line[-1]for line in r)==rec['labelled']
            assert sum(line[-2]for line in r)==len(raw)//32==rec['representatives' if k<21 else 'count']
            allrows+=r
    with gzip.open(J/'phase64/census/atlas131.json.gz','rt')as f:
        mass131=sum(q[6]for q in json.load(f)['graphs'])
    for k,odd,evens,add,n,w in allrows:
        h['classes']+=n;h['mass']+=w
        h['extensions']+=add*w
        if add==0:h['maximal_reps']+=n;h['maximal_mass']+=w
        if evens==0:h['allodd']+=n;h['allodd_mass']+=w
    assert h['extensions']==mass131*131
    h['mass131']=mass131
    checked=dict(totals=dict(h),hist=allrows)
    fp=D/'health.json.gz'
    if '--record' in sys.argv:
        fp.write_bytes(gzip.compress(json.dumps(dict(checked=checked,cpu=cpu()-t),separators=(',',':')).encode(),mtime=0))
    assert checked==json.loads(gzip.decompress(fp.read_bytes()))['checked']
    print(h,len(allrows),max(r[2]for r in allrows),max(r[3]for r in allrows),cpu()-t)
if __name__=='__main__':check()
