"""Compare physical parity classes with the independent inverse-shore computation."""
from filter import *
def cross(t):
    st=cpu();w=read('flat')['words']+read('tri')['words']['17']
    d=P.parent/'mid';Y=json.loads(gzip.decompress((d/'three.gz').read_bytes()))['words']
    cc(d/'key.cpp',t/'key')
    ins=[[3,17,*v]for v in w]+[[a,len(v),*v]for a,v in Y]
    b=run([t/'key'],''.join(' '.join(map(str,row))+'\n'for row in ins).encode()).stdout
    k=list(map(int,b.split()));a=set(k[:len(w)]);y=set(k[len(w):])
    assert len(k)==len(ins)
    out=dict(high=len(a),mid=len(y),high_only=sorted(a-y),mid_only=sorted(i-len(w)for i in y-a),digest=sha(b))
    print(out,cpu()-st)
    return dict(checked=out,cpu=cpu()-st)
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as td:record(P/'cross.gz',cross(Path(td)))

