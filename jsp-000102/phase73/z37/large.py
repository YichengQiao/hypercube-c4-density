"""Run paired terminal and independent cross-check for the broad all-odd family."""
from join37 import *
import itertools
def seal(f):
    with f.open('rb')as s:return hashlib.file_digest(s,'sha256').hexdigest()
def main(o):
    p=o.work;t=cpu();k=o.which
    path=p/('out1p'if k==0 else 'out1b')
    src=p/'stream1'
    if not o.import_run:
        exe=p/f'judge{k}';assert exe.exists()
        kernel=o.ptx/(['pass','other'][k]+'.ptx')if o.ptx else 'cpu'
        with src.open('rb')as fi,path.open('wb')as fo:
            subprocess.run([exe,p/'bank','400',kernel],stdin=fi,stdout=fo,check=True,timeout=o.seconds)
    totals=[0,0,0];miss=[];n=0;hasher=hashlib.sha256()
    with path.open('rb')as fi:
        for l in fi:
            vals=l.split();assert int(vals[0])==n
            a,b,c=map(int,vals[-3:])
            totals[0]+=a;totals[1]+=b;totals[2]+=c
            hasher.update(b' '.join(vals[-3:-1])+b'\n')
            if c:miss.append(n)
            n+=1
    expect=json.loads(gzip.decompress((D/'core1-1-0.json.gz').read_bytes()))['checked']['records']
    assert sum(v[-1]for v in expect)==n
    ck=dict(cases=n,totals=totals,missing=miss,insha=seal(src),pairhash=hasher.hexdigest())
    info=dict(checked=ck,cpu_s=cpu()-t,import_run=o.import_run,outsha=seal(path))
    dest=D/f'large{k}.json'
    if o.record:dest.write_text(json.dumps(info,indent=2)+'\n')
    else:assert ck==json.loads(dest.read_text())['checked']
    print(k,n,totals,len(miss),info['cpu_s'],flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--work',type=Path,required=True)
    a.add_argument('--ptx',type=Path)
    a.add_argument('--record',action='store_true')
    a.add_argument('--which',type=int,default=0)
    a.add_argument('--seconds',type=int,default=3600)
    a.add_argument('--import-run',action='store_true')
    main(a.parse_args())
