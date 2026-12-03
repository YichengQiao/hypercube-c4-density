from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'triple17'))
import geo,gap,pack
edit=geo.edit

# The sign of an edge xy is sx xor sy xor its fixed reference bit.
# Counting selected spokes amounts to one masked population count.
helper="""  auto degree=[&](int x,const V& vars,const auto& N){
     int fixed=0,mask=0,k=0;
     for(int j=0;j<vars.size();j++)if(vars[j]==x)k=1<<j;
     for(int y:N){
         int j=find(vars.begin(),vars.end(),y)-vars.begin();
         assert(j<vars.size());
         mask|=1<<j;fixed|=bit(x,y)<<j;
     }
     return [=](int m){return popcount(unsigned(((m&k?~m:m)^fixed)&mask));};
  };
"""
def opt(t):
    s=(t/'pack.cpp').read_text()
    ix=s.index("  for(auto &[x,Y]:near){")
    s=s[:ix]+helper+s[ix:]
    i=s.index("   for(int m=0;m<1<<f.var.size();m++){")
    j=s.index("   pool.push_back",i)
    s=s[:i]+"""   auto count=degree(x,f.var,Y);
   f.val.resize(1<<f.var.size());
   for(int m=0;m<f.val.size();m++){
       int red=count(m);
       f.val[m]=-charge(clamp(5,red,red+8-h));
   }
"""+s[j:]
    i=s.index("   auto minimumcharge")
    j=s.index("    last[m]=",i)
    s=s[:i]+"""   auto minimumcharge=[](int r,int h){return charge(clamp(5,r,r+8-h));};
   auto count=degree(x,vars,N),partial=degree(x,vars,V(near[x].begin(),near[x].end()));
   V last(1<<nvar);int largest=0;
   for(int m=0;m<int(last.size());m++){
    int r=count(m),h=N.size();int fine=minimumcharge(r,h);
    if(!actual)fine=min(fine,minimumcharge(h-r,h));
    int coarse=actual?minimumcharge(partial(m),near[x].size()):0;
"""+s[j:]
    i=s.index("  long long nodes=")
    s=s[:i]+"""  unsigned long long spins[4]={};
  struct Index{unsigned long long mask[4];int shift[4],xb;};
  vector<Index> index(nv);
  for(int j=0;j<nv;j++){
    auto &z=index[j];int n=0;
    for(int x:B[j].var){
      if(x==order[j])z.xb=n;
      else assert(rank[x]<j);
      z.mask[x>>6]|=1ull<<(x%64);n++;
    }
    for(int k=1;k<4;k++)z.shift[k]=z.shift[k-1]+popcount(z.mask[k-1]);
  }
"""+s[i:]
    i=s.index("   int address=0,xbit=-1;");j=s.index("   for(int val=",i)
    s=s[:i]+"""   auto& ix=index[d];int address=0,xbit=ix.xb;
   spins[x>>6]&=~(1ull<<(x%64));
   for(int k=0;k<4;k++)address|=_pext_u64(spins[k],ix.mask[k])<<ix.shift[k];
"""+s[j:]
    s=edit(s,"spin[x]=val;", "if(val)spins[x>>6]|=1ull<<(x%64);")
    return s

def build(t):
    gap.make(t);pack.build(t)
    s=opt(t)
    geo.cc(t,'opt',s)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True);build(t)
