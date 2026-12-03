from geometry import *
def make(t):
    import os
    os.environ['TWEAK']='-1'
    R=P.parent/'radius'
    src=(R/'worker.cpp').read_text().replace('assert(n==19)','assert(n==17)')
    (t/'spin.cpp').write_text(src)
    sp.run(['g++','-O3','-std=c++20','-mpopcnt','-I',R,t/'spin.cpp','-o',t/'app'],check=True)
    return t/'app'
def part(t,start,step=1,test=None):
    st=cpu()
    words=json.loads(gzip.decompress((P/'flat.gz').read_bytes()))['checked']['words']
    ids=list(range(start,min(len(words),start+500*step),step))
    results=[]
    for k,cap,sch in (test or [(16,150000,0),(17,450000,1)]):
        b=''.join('17 '+' '.join(map(str,words[i]))+' 0\n' for i in ids).encode()
        r=run([t/'app',cap,k,sch],b).stdout
        ids=[i for i,x in zip(ids,r.splitlines(),strict=True)if x==b'x'or x.split()[-1]!=b'1']
        results.append([k,cap,sch,sha(r),len(ids)])
        print(start,len(ids),cpu()-st,flush=True)
    return dict(checked=dict(start=start,steps=results,ids=ids),cpu=cpu()-st)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);make(t)
        for i in range(0,4998,500):record(P/f'fast-{i}.gz',part(t,i))

