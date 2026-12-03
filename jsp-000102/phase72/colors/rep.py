from survey import *
import collections,tempfile,subprocess,time,resource
def cpu():
    x=resource.getrusage(resource.RUSAGE_CHILDREN)
    return x.ru_utime+x.ru_stime+time.process_time()
def small():
    gs=collections.defaultdict(list)
    for u,i,h,w in samples():gs[h].append(w)
    return gs
def rows(gs):
    with tempfile.TemporaryDirectory()as tmp,tempfile.TemporaryFile()as fp:
        for h,words in gs.items():
            fp.write(f'{h} {len(words)}\n'.encode())
            for w in words:fp.write(bytes(u+48 for u in cat(w))+b'\n')
        fp.seek(0)
        exe=Path(tmp)/'orbit'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'rep.cpp','-o',exe],check=True)
        s=subprocess.check_output([exe],stdin=fp)
    return [list(map(int,l.split()))for l in s.splitlines()]
def assemble(gs,name):
    t=cpu()
    v=rows(gs)
    assert sum(x[2]for x in v)==sum(len(r)for r in gs.values())
    assert all(x[3]%x[4]==0 and x[2]<=x[3]//x[4]for x in v)
    print(len(v),sum(x[2]for x in v),round(cpu()-t,3))
    out=D/name
    if out.exists():assert json.loads(gzip.decompress(out.read_bytes()))==v
    else:out.write_bytes(gzip.compress(json.dumps(v).encode(),mtime=0))
if __name__=='__main__':assemble(small(),'small.json.gz')
