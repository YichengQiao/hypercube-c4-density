"""Compile sources for the even-site variant with an ordered spectral cut."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
B=D.parents[2]/'phase72/bulk'
def get():
    s=(B/'alternative.cpp').read_text()
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    sub('for(int seed=0;seed<122;seed++){','''S target;for(int &q:target)cin>>q;
  set<S>types;
  S v;G w;int z=0,m;
  while(inp>>w[0]){
     for(int j=1;j<6;j++)inp>>w[j];inp>>m;
     assert(inp);v=counts(w);sort(v.begin(),v.end());types.insert(v);z++;
  }
  assert(z==12114);
  inp.clear();inp.seekg(0);
  map<S,vector<int>>pre;
  for(int seed=0;seed<z;seed++){''')
    sub('for(int i=0;i<720;i++){','''S c=counts(raw);
    auto seq=pre.try_emplace(c);auto&moves=seq.first->second;
    if(seq.second) for(int i=0;i<720;i++){
        S complement=target;
        for(int d=0;d<6;d++)complement[axes[i][d]]-=c[d];
        sort(complement.begin(),complement.end());
        if(types.contains(complement))moves.push_back(i);
    }
    for(int i:moves){''')
    sub('assert(ims.size()==orbit)','assert(ims.size()*720==moves.size()*orbit)')
    sub('b.reserve(3375360);','size_t expected=0;for(auto&[s,a]:tab)expected+=a.size();b.reserve(expected);')
    sub('assert(b.size()==3375360);','assert(b.size()==expected);cerr<<"bank "<<groups.size()<<" "<<b.size()<<endl;')
    sub('popcount(sel)==52','popcount(sel)==51')
    sub('end(),0)==246','end(),0)==248')
    sub('compute(f,g).count>28','compute(f,g).count>27')
    sub('compute(f,g,~triples).count<=71','compute(f,g,~triples).count<=70')
    sub('struct Data{','struct Data{S req;')
    sub('for(int &q:target)cin>>q;','for(int &q:target)cin>>q;req=target;')
    sub('cin>>q[d];assert','cin>>q[d];assert(q[d]+db.req[d]==85);assert')
    t=(B/'lower.cu').read_text().replace('int start){','int start,int width){').replace('3375360*d','width*d')
    u=(B/'gpu.hpp').read_text().replace('int cap=','int size;int cap=').replace('bank.fill(v);','size=b.b.size();bank.fill(v);').replace('&cap,&lo','&cap,&lo,&size')
    return {'other.cpp':s,'lower.cu':t,'gpu.hpp':u}
def write(w):
    w.mkdir(exist_ok=True)
    for k,v in get().items():(w/k).write_bytes(v.encode())
if __name__=='__main__':write(Path(sys.argv[1]))

