"""Use three of the four independent-site sets on two full prisms."""
from finish import *
from build import pack
from pathlib import Path
def prep101(d,bank):
 t=local.cpu();src=source()
 prep.old.compile(d,src);banks(d)
 V=json.load(gzip.open(HERE/'dual8.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(8)]
 a=json.load(gzip.open(HERE/'low8-small.json.gz'))['checked']['live']
 data=Path(bank).read_bytes()
 assert hash(data)==json.loads((ROOT/'phase83/loose/101bank.json').read_bytes())['checked']['sha']
 with (d/'atlas').open('ab')as fh:
    for row in struct.iter_unpack('<7I',data):fh.write(struct.pack('<8I',*row[:6],6*row[6],0))
 ins=[]
 for i,j,b,x,y in a:
    for s in range(2):ins.append([1,43-(x if s else y),*V[i][s],*F[j][s^b]])
 inp='\n'.join(' '.join(map(str,r))for r in ins).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 return dict(src=hash(src),inp=hash(inp),raw=res.stdout.decode(),orders=[s[2:8]for s in ins])
def solve(d,branch):
 t=local.cpu()
 z=prep101(d,sys.argv[2])if branch=='small'else json.load(gzip.open(HERE/'list8-103.gz'))['checked']
 s='#include <bits/stdc++.h>\nusing namespace std;using U=uint32_t;using Graph=array<U,16>;\n'
 s+=(HERE/'column.inc').read_text().split('struct Sweep')[0].replace('visits>3000','visits>200000')
 s+=r"""
}
using namespace columns;
int main(){
 for(int x=0;x<64;x++)if(popcount(U(x))%2==0)parity|=bit(x);
 int i;while(cin>>i){
   W far;cin>>far;
   Q a=load(),b=load();
   vector<High> V[2];long total=0,links=0,nodes=0,unknown=0;
   for(int k=0;k<2;k++){
      int n;cin>>n;assert(n);
      while(n--){
          High h;cin>>h.index>>h.fee;
          h.graph=load();h.out=capgraph(h.graph,k?b:a);h.far=far;
          assert(eval(h.out,0,0,false).n==64-h.fee);
          V[k].push_back(h);
      }
   }
   assert(cin);
   for(auto &x:V[0])for(auto &y:V[1]){
       if(x.fee+y.fee>43)continue;
       total++;
       if(eval(capgraph(x.graph,y.graph),0,38,false).n<38)continue;
       links++;
       Trial u(x.graph,a,y,0,0,x.fee);
       if(u.go({0,0,0,~W(0)})){
           cerr<<i<<" "<<x.index<<" "<<y.index<<" "<<u.visits<<endl;unknown++;
       }
       nodes+=u.visits;
   }
   cout<<i<<" "<<total<<" "<<links<<" "<<nodes<<" "<<unknown<<endl;
 }
}
"""
 prep.old.compile(d,s.encode())
 F=physical(8);results=defaultdict(list)
 a=json.load(gzip.open(HERE/f'low8-{branch}.json.gz'))['checked']['live']
 @lru_cache(None)
 def encode(g,q):return pack(physical_edges(g,q),6)
 for i,r in enumerate(z['raw'].splitlines()):
    n,v,*g=map(int,r.split())
    results[n].append([i,v,*encode(tuple(g),tuple(z['orders'][n]))])
 inputs=[]
 for idx,(_,j,b,x,y)in enumerate(a):
    inputs.append([idx,F[j]%(1<<64),*split(F[j],b),*split(F[j],b^1)])
    for w in (results[idx*2],results[idx*2+1]):
        inputs.append([len(w)]);inputs.extend(w)
 inp='\n'.join(' '.join(map(str,r))for r in inputs).encode()
 res=sp.run([d/'scan'],input=inp,capture_output=True,check=True)
 rows=[list(map(int,l.split()))for l in res.stdout.splitlines()]
 check=dict(atlas=hash(z['raw'].encode()),input=hash(inp),source=hash(s.encode()),rows=rows,open=res.stderr.decode())
 f=HERE/f'pair8-{branch}.gz'
 print(len(rows),list(map(sum,zip(*rows))),local.cpu()-t)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:solve(Path(d),sys.argv[1])
