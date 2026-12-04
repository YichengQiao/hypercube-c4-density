"""List the surviving concrete high and low prisms and test their overlap."""
from low import *
sys.path.insert(0,str(ROOT/'phase88/positive'))
from build import independent,edges
from itertools import chain
def source():
 s=(HERE/'exact.cpp').read_text()
 a='best=min(best,value(h));if(best<=low)break;'
 b='''int r=value(h);
          if(r<best)for(auto e:v)if(r<=e.limit){
             cout<<e.i<<" "<<r;
             for(auto x:g)cout<<" "<<x;
             cout<<"\\n";
          }'''
 assert s.count(a)==1
 return s.replace(a,b).replace('cout<<q<<\'\\n\';','').encode()
def physical_edges(g,v):
 p=sorted(range(6),key=lambda j:v[j])
 def physical(x):return sum((x>>j&1)<<k for j,k in enumerate(p))
 return {tuple(sorted([physical(x),physical(x^(1<<j))]))for j,a in enumerate(g)
         for u in range(32)if a>>u&1 for x in [u+32*(u.bit_count()%2)]}
def run(k,d,bank):
 t=local.cpu();src=source()
 prep.old.compile(d,src);banks(d)
 V=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(k)]
 a=json.load(gzip.open(HERE/f'low{k}-small.json.gz'))['checked']['live']
 data=Path(bank).read_bytes()
 assert hash(data)==json.loads((ROOT/'phase83/loose/101bank.json').read_bytes())['checked']['sha']
 with (d/'atlas').open('ab')as fh:
    for row in struct.iter_unpack('<7I',data):fh.write(struct.pack('<8I',*row[:6],6*row[6],0))
 ins=[];results=defaultdict(list)
 for i,j,b,x,y in a:
    for s in range(2):ins.append([1,43-(x if s else y),*V[i][s],*F[j][s^b]])
 inp='\n'.join(' '.join(map(str,r))for r in ins).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 for line in res.stdout.splitlines():
    n,s,*g=map(int,line.split())
    assert len(g)==6
    E=physical_edges(g,ins[n][2:8])
    results[n].append((E,s))
 print([(j,len(v))for j,v in results.items()])
 counts=Counter();tuples=[]
 far=physical(k)
 for h in range(len(a)):
    for (X,r),(Y,s)in product(results[2*h],results[2*h+1]):
       if r+s>43:continue
       S,M=independent(X&Y,6,0)
       counts[len(S)]+=1
       if len(S)<38:continue
       _,j,b,_,_=a[h]
       E=[X&Y,X&edges(F[j][b]),Y&edges(F[j][1-b])]
       demand=[38,64-r,64-s]
       assert r+s==43 and len(S)==38
       def remaining(e,ban):
           return len(independent({p for p in e if not set(p)&ban},6,0)[0])-len(ban)
       must=[]
       for e,d0 in zip(E,demand):
           assert remaining(e,set())==d0
           must.append({x for x in range(64) if remaining(e,{x})<d0})
       link={x for x in range(64)if far[j]>>x&1}
       caps=[remaining(E[i],link&must[(i+1)%3]&must[(i+2)%3])for i in range(3)]
       assert any(c<m for c,m in zip(caps,demand)),caps
       tuples.append([j,b,demand,caps])
 print(counts)
 check=dict(source=hash(src),input=hash(inp),output=hash(res.stdout),
            sizes=[len(results[n])for n in range(len(ins))],caps=sorted([list(x)for x in counts.items()]))
 check['tuples']=tuples
 f=HERE/f'finish{k}.json'
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=check,cpu=local.cpu()-t),indent=2)+'\n')
 else:assert json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d),sys.argv[2])
