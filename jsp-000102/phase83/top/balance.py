from volume import *
def order(t):
    rows=[r for r in groups(15) if r[0]==11 and r[2]<=32]
    choices=sorted({tuple(r[:4])for r in rows},key=lambda k:(k[1]==12,k))
    return [t/('_'.join(map(str,r))+'.gz') for r in choices]
if __name__=='__main__':
    t=Path('/tmp/el83')
    x=reduce(t,order(t))
    print(len(x),Counter(tag for tag,w in x))
    b=json.loads(gzip.decompress((t/'all.gz').read_bytes()))
    assert all(tag==q and tuple(w)==p for (tag,w),(q,p)in zip(b,x))
    (t/'rest.gz').write_bytes(gzip.compress(json.dumps(x[len(b):]).encode(),mtime=0))
