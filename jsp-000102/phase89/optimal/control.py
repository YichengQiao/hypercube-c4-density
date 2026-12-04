from boards import *
import json,gzip,time
f=HERE/'control.gz'
labels=['210004','211004','220004','221004']
def main(record):
    if not __debug__: raise ValueError()
    start=time.process_time()
    data={} if record else json.loads(gzip.decompress(f.read_bytes()))['data']
    for label in labels:
        cs=model(label);sha=digest(dimacs(cs))
        if record:
            from pysat.solvers import Glucose4
            with Glucose4(bootstrap_with=cs)as s:
                assert s.solve()
                data[label]=dict(sha=sha,positive=[v for v in s.get_model() if v>0])
        assert data[label]['sha']==sha
        y=set(data[label]['positive'])
        assert all(any((abs(v)in y)==(v>0) for v in c)for c in cs)
        h,a,m=({e for e in range(1024) if fun(e)in y} for fun in (source,addition,deletion))
        assert (len(h),len(a),len(m))==(682,4,5) and not h&a and m<=h
        g=h-m|a
        assert all(len(set(F)&h)%2 and len(set(F)&g)<4 for F in SQ)
        print(label,len(h),len(g))
    if record:
        f.write_bytes(gzip.compress(json.dumps(dict(data=data,cpu=time.process_time()-start)).encode(),mtime=0))
if __name__=='__main__':main('--record'in sys.argv)
