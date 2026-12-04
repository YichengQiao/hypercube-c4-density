"""Pack the entire original ordered formulas. No dependence on core membership."""
from extract import *
import gzip
def encode(rows):
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    U=[]
    for i in range(0,len(rows),32):
        a=rows[i:i+32];w=max(map(len,a))
        b=0
        for c in a[::-1]:
            b<<=17*(w-len(c))
            for l in c[::-1]:
                assert 0<abs(l)<65536
                b=(b<<17)+2*abs(l)+(l<0)
        U.append(str(w)+' '+str(b))
    # Inverse decoding of all rows, independently by absolute slot indices.
    for i,s in enumerate(U):
        w,b=map(int,s.split())
        for j,row in enumerate(rows[i*32:i*32+32]):
            z=[]
            for k in range(w):
                a=(b>>(17*(j*w+k)))%131072
                if not a:break
                z.append(-(a//2)if a&1 else a//2)
            assert z==row
    return '\n'.join(U)
def gen(i,c,X):
    return '\n'.join([
        'prove_mix C%d %s'%(i,json.dumps(X)),
        'dense_mix C%d %s'%(i,json.dumps(encode(c))),
        'namespace MixKernel92.C%d'%i,
        'def count : Nat := %d'%len(c),
        'theorem included : present count full core = true := by decide +kernel',
        'theorem noModel (v : Nat → Bool) : ¬ Model count full v :=',
        '  fun h => impossible v (subset count full v h core included)',
        '#print axioms included',
        '#print axioms noModel',
        'end MixKernel92.C%d'%i,''])
def export(dest,ids):
    pkts=json.loads(gzip.decompress((P/'packets.json.gz').read_bytes()))
    data=groups();book=json.loads((old/'index.json').read_text())['groups']
    for i in ids:
        c,n=model(data[i]);f=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
        assert H(f)==book[i]['cnf']
        header='import Dense92\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n'
        (dest/f'Full{i}.lean').write_bytes((header+gen(i,c,pkts[i])).encode())
if __name__=='__main__':
    if not __debug__:raise ValueError
    export(Path(sys.argv[1]),list(map(int,sys.argv[2:]))or range(64))
