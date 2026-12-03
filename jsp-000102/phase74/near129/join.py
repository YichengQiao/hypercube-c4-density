from atlas import *
F=J/'phase73/min37'
sys.path.insert(0,str(J/'phase73/near247'))
from spectra import catalogue
def material():
    s=(F/'independent.cpp').read_text().replace('long tests=0','long pre=0,wide=0,tests=0')
    e=(F/'extra.hpp').read_text().replace('n==27','n==26').replace('n==28','n==27').replace('==37','==38').replace('==36','==37')
    e=e.replace('if(popcount(Z)==37)exact36++;','if(popcount(Z)==38){wide++;return;}').replace('if(dominates!=~0ull)return;','')
    s=s[:s.index('   assert(n==27);fits++;')]+e+'\n'+s[s.index('}\nint main('):]
    s=s.replace('int main(',(D/'filter.h').read_text()+'\nint main(')
    s=s.replace('while(n--){G a=mark(cin,26,130);','map<G,int> orb;while(n--){G a=mark(cin,26,129);cin>>orb[a];')
    s=s.replace('vector<pair<G,Adj>> other(high.begin(),high.end());',"""vector<Stage> other[5];
    for(auto &[g,r]:high){
       for(int i=0;i<5;i++)if(popcount(g[i])==23)other[i].emplace_back(g,r);
    }
    for(auto&l:other)assert(l.size()==6144);
    set<array<int,5>> req; cin>>n;
    while(n--){array<int,5>a;for(auto&v:a)cin>>v;req.insert(a);}
    """)
    s=s.replace('for(int j=0;j<int(T.size());j++){','if(orb[a]==46080)aut.push_back(0);else for(int j=0;j<int(T.size());j++){')
    s=s.replace('assert(!aut.empty());','assert(orb[a]*aut.size()==46080 && T[0].push(a)==a);')
    s=s.replace('auto v=adj(a);for(const auto&[b,w]:other)check(a,b,v,w,aut);',
      """auto v=adj(a);Stage u(a,v);
       for(int d=0;d<5;d++){
         array<int,5> r;for(int j=0;j<5;j++)r[j]=popcount(a[j])+21+2*(j==d);
         sort(r.begin(),r.end());if(!req.count(r))continue;
         for(const auto&b:other[d]){pre++;if(!impossible(u,b))check(a,b.raw,v,b.next,aut);}
       }""")
    s=s.replace('<<tests','<<pre<<" "<<wide<<" "<<tests')
    return s
def calc(o):
    t=cpu();exe=o.work/'join'
    s=material().encode()
    subprocess.run(['g++','-march=native','-std=c++20','-O3','-x','c++','-','-o',exe],check=True,input=s)
    a=gzip.decompress((D/'atlas.gz').read_bytes())
    assert digest(a)==json.loads((D/'atlas.json').read_text())['checked']['packed_sha']
    low=[q[:7]for q in struct.iter_unpack('<8I',a)if (sum(p.bit_count()%2 for p in q[:6])==1)==(o.group==1)][::o.stride]
    high=json.load(gzip.open(F/'prisms.json.gz'))['high']
    req=sorted({v[1:]for v,r in catalogue()if v[0]==37})
    b=[]
    for arr in low,high,req:
        b.append(str(len(arr)));b.extend(' '.join(map(str,x))for x in arr)
    data='\n'.join(b).encode()
    out=o.work/f'join{o.group}.txt'
    with out.open('wb')as f:
        p=subprocess.run([exe],stdout=f,stderr=subprocess.PIPE,input=data,timeout=o.time)
    print(p.stderr.decode(),cpu()-t,flush=True)
    p.check_returncode()
    with out.open('rb')as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
    hist=collections.Counter()
    for line in out.open():hist['-'.join(map(str,sorted(map(int,line.split()[-6:]))))]+=1
    v=dict(source=digest(s),input=digest(data),stats=list(map(int,p.stderr.split())),sha=sha,hist=hist)
    print(v,cpu()-t,flush=True)
    if o.stride==1:
        f=D/f'join{o.group}.json'
        if o.record:f.write_text(json.dumps(dict(checked=v,cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=2)+'\n')
        assert v==json.loads(f.read_text())['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('group',type=int,choices=(1,3))
    p.add_argument('--time',type=int,default=150);p.add_argument('--stride',type=int,default=1)
    p.add_argument('--record',action='store_true')
    calc(p.parse_args())
