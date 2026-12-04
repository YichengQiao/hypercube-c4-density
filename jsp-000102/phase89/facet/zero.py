"""Price complete prism requirements on every diameter of affine gap 0."""
from dual import *
import hashlib,resource
def hash(s):return hashlib.sha256(s).hexdigest()
def link(f,i,b):
    return sum((f>>(64*(i+1)+2*t+b)&1)<<t for t in range(32))
def build(d):
 s=(local.A/'single.cpp').read_text().split('int main(int ac')[0].replace('int want=popcount(h)==3?41:39;', 'int want=36+2*popcount(h)-gap;').replace('void lessChart','int gap;\nvoid lessChart')
 s+=(local.D/'joint.cpp').read_text().split(' map<G,States>state;')[0]
 s+=r"""
 int n;
 while(cin>>n){
    G a,b;
    for(auto&x:a)cin>>x;
    for(auto&x:b)cin>>x;
    U w,z=0;cin>>w;
    for(int j=0;j<32;j++)if(w>>xx(j)&1)z|=1u<<j;
    States x(a),y(b);Price p{x,y,z,{}};
    while(n--){
       int cut,sz,budget;
       cin>>cut>>budget>>sz;
       int best=budget+1;
       while(sz--){
          int i,j;cin>>i>>j;assert(to[i]>=0&&to[j]>=0);
          best=min(best,p.lower(to[i],to[j],cut,best-1));
       }
       cout<<best<<"\n";
    }
 }
 cerr<<compares<<" "<<capped<<" "<<forcedtest<<endl;
}
"""
 prep.old.compile(d,s.encode())
 return hash(s.encode())
def run(k,d):
 t=local.cpu();src=build(d)
 z=json.load(gzip.open(HERE/f'dual{k}.json.gz'))
 B,C,U,V,L,G=shape(k,d)
 assert json.loads(json.dumps(V))==z['splits']
 idx={x:i for i,x in enumerate(B)};F=physical(k)
 cuts=defaultdict(dict)
 @lru_cache(None)
 def key(f,b,i):return (*chamber(F[f],i,b,0),*chamber(F[f],i,b,1),link(F[f],i,b))
 def cases(f,s,q):
    return [(key(f,s,i),(q,i))for i,a in enumerate(q[:5])if a+136-2*q[-1]-sum(q[:5])==0]
 for j,f,s,x,y in z['live']:
    for u in range(2):
       for A,R in cases(f,s^u,V[j][u]):cuts[A][R]=max(cuts[A].get(R,0),43-(x if u else y))
 raw=[];dest=[]
 def add(v):raw.append(' '.join(map(str,v)))
 import itertools as it
 add([len(B),*it.chain.from_iterable(B)])
 for A,c in cuts.items():
    add([len(c),*A])
    for (q,i),m in c.items():
       rows=L(q,i)
       add([q[i],m,len(rows),*(idx[u]for r in rows for u in r)])
       dest.append((A,(q,i)))
 inp='\n'.join(raw).encode()
 print('presets',len(cuts),len(dest),len(inp),flush=True)
 def lim():resource.setrlimit(resource.RLIMIT_CPU,(144,144))
 res=sp.run([d/'scan'],input=inp,capture_output=True,check=True,preexec_fn=lim)
 score=dict(zip(dest,map(int,res.stdout.split()),strict=True))
 keep=[]
 for j,f,s,x,y in z['live']:
    r=max([x]+[score[h]for h in cases(f,s,V[j][0])])
    v=max([y]+[score[h]for h in cases(f,s^1,V[j][1])])
    if r+v<=43:keep.append([j,f,s,r,v])
 check=dict(input=hash(inp),source=src,output=hash(res.stdout),steps=list(map(int,res.stderr.splitlines()[-1].split())),live=keep)
 file=HERE/f'zero{k}.json.gz'
 cpu=local.cpu()-t
 print('remaining',len(keep),check['steps'],cpu,flush=True)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=cpu)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
