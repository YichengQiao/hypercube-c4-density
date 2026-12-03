"""Classify prisms by ordinary addability. Outputs source IDs for saturated strata."""
from domain import *
sys.path.insert(0,str(D.parent/'equality'))
from pairs import compile,source,cpu
import tempfile,subprocess
def make():
    return source().split('struct Seeds')[0]+(D.parent/'equality/add.cpp').read_text().split('int main')[0]+r"""
int main(){
 for(int t:{26,25}){
    int n;cin>>n;
    while(n--){
      G s;for(U&k:s)cin>>k;int size;cin>>size;
      int j=0;while(popcount(s[j])!=t)j++;
      array<int,6>p{0,1,2,3,4,5};swap(p[j],p[5]);s=Move(p,0).apply(s);
      auto v=candidates(s);cout<<v.size();
      for(auto [i,u]:v)cout<<" "<<i<<" "<<u;cout<<"\n";
    }
 }
}
"""
def lines(data):
    b=[]
    for s in data:b+=[str(len(s))]+[' '.join(map(str,r))for r in s]
    return ('\n'.join(b)+'\n').encode()
def run(rec):
    t=cpu();lo,hi,_=inputs()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';compile(make(),exe)
        out=subprocess.check_output([exe],input=lines([lo,hi]))
    rows=[list(map(int,s.split()))for s in out.splitlines()]
    subsets=[rows[:len(lo)],rows[len(lo):]]
    hs=[]
    for bank,v in zip((lo,hi),subsets):
        hist=collections.Counter();volume=collections.Counter()
        for r,s in zip(bank,v,strict=True):
            hist[s[0]]+=1;volume[s[0]]+=r[6]//6
        hs.append([[n,k,volume[n]]for n,k in sorted(hist.items())])
    ck=dict(summary=hs,stream_sha=sha(out))
    file=D/'candidates.json.gz'
    if rec:file.write_bytes(gzip.compress(json.dumps(dict(rows=subsets,checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    assert read(file)['checked']==ck and read(file)['rows']==subsets
    print(ck,cpu()-t)
if __name__=='__main__':run('--record'in sys.argv)
