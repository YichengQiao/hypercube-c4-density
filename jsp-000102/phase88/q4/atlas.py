"""Check the quota-book coverage and the physical normalizations."""
from control import *

def extract():
 s=source().decode()
 return (s[:s.index(' gr.resize(2);')] + r'''
 for(gap=0;gap<=2;gap++){
    small.clear();seen.clear();
    for(unsigned t=1;t<65536;t++)if(popcount(t)>=2&&popcount(t)<=4)lessChart(t);
    map<V,long> totals;
    for(auto w:small){
       auto one=[&](int x,int i){return w[i]>>((x% (1<<i)) + ((x>>(i+1))<<i))&1;};
       for(int i=0;i<5;i++)for(int j=0;j<i;j++)
          for(int u=0;u<32;u++)if(!(u&(1<<i|1<<j)))
            assert(!(one(u,i)&&one(u,j)&&one(u^(1<<j),i)&&one(u^(1<<i),j)));
       V a=spec(w);sort(a.begin(),a.end()-1);
       ++totals[a];
    }
    for(auto [u,n]:totals){cout<<gap;for(int i:u)cout<<" "<<i;cout<<" "<<n<<endl;}
 }
}
''').encode()
def check(d):
 m,book,cs,L,ps,F=getp(d)
 src=extract();old.compile(d,src)
 raw=sp.check_output([d/'scan'])
 quota=set()
 cnt=[0,0,0]
 for line in raw.splitlines():
    g,*a,h,n=map(int,line.split())
    assert g==68-2*h-sum(a)
    cnt[g]+=n
    quota.update((*b,h)for b in it.permutations(a))
 assert quota==set(book)
 prices=json.load(gzip.open(HERE4/'prices.json.gz'))
 table=prices['roots'].splitlines()
 assert len(table)==4*len(F)
 roots=set()
 for i,w in enumerate(F):
    chambers=unpacked(w)[0]
    for j,z in enumerate(chambers):
       row=list(map(int,table[4*i+j].split()))
       y,pi,a=row[:5],row[5:10],row[10]
       assert sorted(pi)==list(range(5))and pi[4]==4 and 0<=a<32
       for u in range(32):
          t=a^sum((u>>k&1)<<pi[k]for k in range(5))
          for b,c in enumerate(pi):
             assert (z[b]>>slot(u,b)&1)==(y[c]>>slot(t,c)&1)
       roots.add(tuple(y))
 return dict(quota_count=len(quota),normalizations=len(table),classes=len(roots),gaps=cnt,source=digest(src),direct=digest(raw))
if __name__=='__main__':
 if not __debug__:raise ValueError()
 t=cpu()
 with tempfile.TemporaryDirectory()as d:z=check(Path(d))
 f=HERE4/'atlas.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=z,cpu=cpu()-t),indent=1)+'\n')
 else:assert z==json.loads(f.read_text())['checked']
 print(z)
