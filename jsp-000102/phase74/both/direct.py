"""Reverse test on original unpromoted prisms, from physical faces and omitted sites."""
from align import *
import random,struct
ADD=r"""
vector<pair<int,int>> candidates(G g){
   G blocked=g;
   for(int i=0;i<6;i++)for(int j=0;j<i;j++)
     for(int x=0;x<64;x++)if(!((x>>i|x>>j)&1)){
        int side[4]={i,j,i,j},site[4]={x,x,x+(1<<j),x+(1<<i)};
        int n=0,h=0;
        for(int k=0;k<4;k++)if(!bit(g,side[k],site[k]))h=k,n++;
        assert(n);
        if(n==1)blocked[side[h]]|=1u<<slot(site[h],side[h]);
     }
   vector<pair<int,int>> z;
   for(int d=0;d<5;d++)for(int x=0;x<64;x++)if(!(x>>d&1)&&!bit(blocked,d,x))z.emplace_back(d,x);
   return z;
}
"""
NEED=r"""
    W z=required;
    if(cost==27)for(W u=~drop;u;u&=u-1){
      int i=countr_zero(u);
      A sub=links;
      if(i<32)sub[i]=0;else for(auto&w:sub)w&=~(1u<<(i-32));
      if(rank27(sub,sub)+popcount(forbidden)==27)z|=1ull<<i;
    }
    W sites=0;
    for(int x=0;x<64;x++)if(z>>((x&31)+(popcount(U(x))%2)*32)&1)sites|=1ull<<x;
    print(cout,b.s,t.s,sites);
"""
def run(rec):
    t=cpu();lo,hi,q=inputs()
    add=read(D/'candidates.json.gz')['rows'][0]
    bins=collections.defaultdict(list)
    for i,(g,c)in enumerate(zip(lo,add)):bins[sig(g),c[0]].append(i)
    rng=random.Random(74246)
    ids=[i for k,idx in sorted(bins.items())for i in rng.sample(idx,min(4,len(idx)))]
    src=source().split('int main(')[0].replace('assert(n>=26);','')
    eq=D.parent/'equality'
    src+=(eq/'add.cpp').read_text().split('vector<pair')[0]+ADD+'\nusing W=uint64_t;\n'+(eq/'joins.cpp').read_text().split('int main')[0]
    m=(D/'block.cpp').read_text().replace('v[5+cost-25]++;','v[5+cost-25]++;'+NEED).replace('cout<<n<<" ";cout<<endl;','cerr<<n<<" ";cerr<<endl;')
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile(src+m,exe);v=Path(td)/'v'
        with v.open('wb')as f:
            run=subprocess.run([exe],input=lines([[lo[i]for i in ids],hi,q]),stdout=f,stderr=subprocess.PIPE,timeout=55,check=True)
        rows=[[i,*map(int,s.split())]for i,s in zip(ids,run.stderr.splitlines(),strict=True)]
        assert rows==read(D/'block.json')['checked']['rows']
        compile(build(),exe)
        data=subprocess.check_output([exe,v],input=lines([q]))
    def key(row):return row[:56]+row[60:62]
    keys={key(data[i:i+64])for i in range(0,len(data),64)};n=len(keys)
    bank=Path(sys.argv[1]);assert stamp(bank)==read(D/'aligned.json')['checked']['file']
    with bank.open('rb')as f:
        while p:=f.read(64):keys.discard(key(p))
    assert not keys
    ck=dict(roots=len(ids),tested=sum(r[1]+r[9]for r in rows),matching_and_saturation=len(data)//64,unique=n,found=n,sha=sha(data))
    obj=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    file=D/'direct.json'
    if rec:file.write_text(json.dumps(obj,indent=1)+'\n')
    assert read(file)['checked']==ck
    print(obj)
if __name__=='__main__':run('--record'in sys.argv)
