"""Select actual charts at equally spaced indices in the T17 subcatalogue."""
from run import *
def generate(f,v,n):
    st=geo.cpu()
    b=gzip.decompress(f.read_bytes())
    w=json.loads(b)['words']
    idx=[i for i,(a,r)in enumerate(w)if a==v and len(r)==17]
    sample=[idx[len(idx)*i//n]for i in range(n)]
    assert len(set(sample))==n
    checked=[geo.sha(b),len(w),len(idx),[[i,w[i][1]] for i in sample]]
    dest=D/f'sample{v}.gz'
    if '--record'in sys.argv:
        dest.write_bytes(gzip.compress(json.dumps(dict(checked=checked,cpu=geo.cpu()-st)).encode(),mtime=0))
    else:assert json.load(gzip.open(dest))['checked']==checked
    print(checked[:3],geo.cpu()-st)
if __name__=='__main__':generate(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
