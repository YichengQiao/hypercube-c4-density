from scan13 import *
from collections import defaultdict,Counter
def read(fn):return json.loads(gzip.decompress((D/fn).read_bytes()))['checked']
def groups(check=True):
    m=read("groups.json.gz");base=rows()
    out=[];seen=set()
    for h,xs in m:
        zs=[]
        for i,t,p in xs:
            k,_,*q=base[i]
            assert i not in seen;seen.add(i)
            p=list(map(int,p))
            assert sorted(p)==list(range(6)) and 0<=t<64
            if check:
                r=0
                for x in range(64):
                    if k>>x&1:
                        r|=1<<sum(((x^t)>>j&1)<<d for d,j in enumerate(p))
                assert r==h
            zs.append(tuple(q[j]for j in p))
        assert len(zs)==len(set(zs))
        out.append((h,zs))
    assert len(seen)==len(base)
    return out
def rows():return sum((read(f'{t}.json.gz')['rows']for t in (35,36)),[])
def main():
    t=cpu();data=rows()
    with tempfile.TemporaryDirectory()as a:
        p=Path(a)
        subprocess.run(['g++','-O3','-march=native','-std=c++20',J/'phase72/p246/group.cpp','-o',p/'g'],check=True)
        s=''.join(str(row[0])+'\n'for row in data).encode()
        out=subprocess.check_output([p/'g'],input=s).decode().splitlines()
    assert len(out)==len(data)
    r=defaultdict(list)
    for i,z in enumerate(out):
        h,x,v=z.split()
        r[int(h)].append([i,int(x),v])
    ck=[[h,xs]for h,xs in sorted(r.items())]
    dest=D/'groups.json.gz'
    if '--record'in sys.argv:dest.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert ck==read(dest.name)
    gs=groups()
    print('groups',len(gs),'in',len(data),'largest',max(len(v)for t,v in gs),'cpu',cpu()-t)
if __name__=='__main__':main()
