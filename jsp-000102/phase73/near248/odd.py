from ledger import *
def run():
    t=cpu();gs=remaining()
    ids=[h for h,qs in sorted(gs.items())if any(all(v%2 for v in q)for q in qs)]
    with tempfile.TemporaryDirectory()as td:
        a=Path(td)/'x'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'odd.cpp','-o',a],check=True)
        rows=subprocess.check_output([a],input='\n'.join(map(str,ids)),text=True)
    rows=[list(map(int,r.split()))for r in rows.splitlines()]
    assert ids==[row[0]for row in rows]
    total=0
    for h,score,m1,m2,sp,z in rows:
        if score<56:continue
        assert 46080%z==0 and m1*m2%2==0
        assert all(sum(h>>x&1 for x in range(64)if x>>i&1)<=6 for i in range(6))
        total+=46080//z*(m1*m2//2)
    ck=dict(rows=rows,graphs=total)
    w=D/'odd.json.gz'
    if '--record'in sys.argv:w.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert read(w)['checked']==ck
    print('hist',collections.Counter(r[1]for r in rows),'labelled',total,'CPU',cpu()-t)
if __name__=='__main__':run()
