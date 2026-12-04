"""Direct prices for deficit-two chambers on the remaining lower prism."""
from exact import *
def cases(k):
    V=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
    a=json.load(gzip.open(HERE/f'exact{k}-small.json.gz'))['checked']['live']
    return [(i,j,b,x,y)for i,j,b,x,y in a if V[i][0][-1]==26 and not(k==8 and V[i][0]==[20,20,20,21,20,26])]
def setup(k,d):
 t=local.cpu()
 B,C,U,V,L,G,T=load(k,d)
 F=physical(k)
 R=json.load(gzip.open(HERE/f'prices{k}.gz'))['roots'].splitlines()
 ix={q:i for i,q in enumerate(B)}
 Z={}
 for i,j,b,x,y in cases(k):
    side=int(sum(V[i][0])>=130)
    q=V[i][side]
    cost=43-(x if side else y)
    for p in range(5):
       if q[p]+136-2*q[-1]-sum(q[:5])!=2:continue
       for q0,q1 in L(q,p):
          if gap(q0)==gap(q1):continue
          g=int(gap(q0)==0)
          u=(q0,q1)[g];v=(q0,q1)[1-g]
          assert gap(u)==2 and gap(v)==0 and u[4]>=11
          r=tuple(map(int,R[20*j+4*p+2*(side^b)+g].split()))
          z=tuple(u[r[5:10].index(t)]for t in range(5))
          m=cost-int(T[j,p,side^b,1-g,ix[v]])
          if m<int(T[j,p,side^b,g,ix[u]]):continue
          key=r[:5]+z
          Z[key]=max(Z.get(key,0),m)
 print(len(Z),Counter(Z.values()),Counter(x[-1]for x in Z),local.cpu()-t,flush=True)
 return Z
def run(k,d):
 t=local.cpu()
 Z=setup(k,d)
 cards=json.loads((ROOT/'phase63/nextfaces/high-five.json').read_text())
 cards=[[w>>(i*16)&65535 for i in range(5)] for n,w,_ in cards if n==55]
 vals=[*[[len(cards)]],*cards,*[(*key,cost)for key,cost in sorted(Z.items())]]
 inp='\n'.join(' '.join(map(str,r))for r in vals).encode()
 s=prep.focus.source().decode().split('int main(int ac,char**av)')[0]
 c=(local.D/'price.cpp').read_text()
 c=c.replace('map<V,vector<Graph>>B;',"""int nr;cin>>nr;
 for(int j=0;j<nr;j++){
    G a;for(auto&x:a)cin>>x;
    for(int i=0;i<5;i++)if(popcount(a[i])==11){
       V p{0,1,2,3,4};swap(p[4],p[i]);
       small.insert(Move(p,0).apply(a));
    }
 }
 map<V,vector<Graph>>B;""")
 c=c.replace('int best=0;', 'int best=max(0,31-m);m=32;')
 src=(s+c).encode()
 prep.old.compile(d,src)
 def lim():resource.setrlimit(resource.RLIMIT_CPU,(240,240) if '--record' in sys.argv else (900,900))
 z=sp.run([d/'scan','2'],input=inp,capture_output=True,check=True,preexec_fn=lim)
 check=dict(input=hash(inp),src=hash(src),data=z.stdout.decode())
 f=HERE/f'deep{k}.gz'
 print(len(z.stdout),local.cpu()-t)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
