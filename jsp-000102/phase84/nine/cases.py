from three import *
def expand(t):
    src=dict(rows=rows(),meta=[],passes=[])
    allw=[]
    for a in (12,14,16,18):
        f=t/f'9_{a}_{46-a}_3.gz'
        raw=gzip.decompress(f.read_bytes());xs=json.loads(raw)
        src['meta'].append([a,hash(raw),[r for r in xs if r[0]!='word']])
        allw.extend((a,r[1:])for r in xs if r[0]=='word')
    assert all(len(w)==15 for a,w in allw)
    def stream(rows,head=''):
        return ''.join(head+' '.join(map(str,w))+'\n'for a,w in rows).encode()
    for name,path in [('screen',HERE/'screen.cpp'),('key',M/'key.cpp')]:
        sp.run(['g++','-O3','-mpopcnt','-std=c++20',path,'-o',t/name],check=True)
    flag=list(map(int,sp.check_output([t/'screen'],input=stream(allw)).split()))
    counts=Counter((r[0],i)for r,i in zip(allw,flag,strict=True))
    assert set(flag)<={0,1,2}
    good=[r for r,i in zip(allw,flag,strict=True)if i==2]
    raw=sp.check_output([t/'key'],input=stream(good,'9 15 '))
    ids=list(map(int,raw.split()))
    W=[r for j,(r,i)in enumerate(zip(good,ids,strict=True))if i==j]
    for a in (12,14,16,18):
        src['passes'].append([a,*[counts[a,j]for j in range(3)],sum(p==a for p,w in W)])
    src['flags']=hash(bytes(flag));src['ids']=hash(raw)
    src['reps']=hash(encode(W))
    print('classes',len(W),src['passes'],flush=True)
    return src,W
if __name__=='__main__':
    t=Path('/tmp/k384')
    a=expand(t);(t/'small.gz').write_bytes(gzip.compress(encode(a),mtime=0))
