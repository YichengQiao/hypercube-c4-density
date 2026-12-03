from color import *
def classifier():
    impl=(J/'phase72/mixed/audit.cpp').read_text().split('unordered_map<G,int,Hash> five;')[0]
    emit="""
 U holes;
 map<G,array<G,2>> reps;
 """
    hook="""
 G g{};g[5]=~holes;
 for(int i=0;i<80;i++){
    int d=axis[i],k=stride(d,tail[i]);
    if(c[i]==2) g[d]|=65537u<<k;
    if(c[i]==1) g[d]|=1u<<(k+16*(ref[i]^int(x>>rootId[root(i)]&1)));
 }
 legal(g,6);
 auto cls=classify<6>(g);
 auto &info=reps[cls.word];
 if(!info[1][0])info[0]=g;
 assert(info[0][5]==g[5]);
 info[1][0]++;info[1][1]=cls.aut;
 """
    out=source().replace('struct Face',emit+'\nstruct Face').replace('if(!left){count++;','if(!left){'+hook+'count++;').replace('cin>>id>>val','cin>>id>>holes>>val')
    out=out.split('        cout<<id<<')[0]+"""
 }
 for(auto &r:reps){
     auto z=r.second;
     for(auto u:z[0])cout<<u<<" ";
     cout<<z[1][0]<<" "<<z[1][1]<<endl;
 }
}"""
    return impl+'\n'+out
def main():
    start=cpu();hs=set(h for h,x in dataset());aut={}
    for h in hs:
        sites={x for x in range(32)if h>>x&1};n=0
        for p in itertools.permutations(range(5)):
            perm=[sum(1<<p[j]for j in range(5)if x>>j&1)for x in sites]
            for t in range(32):
                if {x^t for x in perm}==sites:n+=1
        aut[h]=n
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'compress'
        subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=classifier().encode(),check=True)
        out=subprocess.check_output([exe],input=data(True),timeout=24)
    g=[list(map(int,row.split()))for row in out.splitlines()]
    counts=json.loads(gzip.decompress((D/'counts.json.gz').read_bytes()))['checked']
    assert sum(t[3]for t in counts)==sum(r[-2]for r in g)
    for r in g:
        assert r[6]*r[7]==aut[0xffffffff^r[5]]
    print(len(g),sum(7680//r[-1]for r in g),Counter(tuple(sorted(v.bit_count()for v in r[:5]))for r in g),cpu()-start)
    dst=D/'cards.json.gz'
    if '--record'in sys.argv:dst.write_bytes(gzip.compress(json.dumps(dict(checked=g,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(dst.read_bytes()))['checked']==g
if __name__=='__main__':main()
