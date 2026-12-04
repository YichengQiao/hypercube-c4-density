"""Condition each anchor on an upper price for the joins in its other half."""
from rare import *
def prepare(d):
 start,E=data(d,True);selected,book,_=setup(d)
 _,up,cap=links(d);requests=defaultdict(set)
 M=[];cards=json.loads((HERE/'rare8.json').read_text())
 for i,v in enumerate(cards):
    r=v['group'];h=v['high']
    q7=sum(t<<((b+1)*64+2*n)for b,w in enumerate(h)for n in range(32)if (t:=(w>>n&1)))
    out=[];M.append(out)
    for p,W in selected[r][-1]:
       opts=[]
       for a,c,x,y in W:
          b=int(gap(a)>gap(c))
          other=chamber(q7,p,0,1-b)
          sig=tuple(u.bit_count()for u in other)
          v=(a,c)[1-b]
          fee=32-up(v,sig)
          key=(*other,*v)
          if gap(v)==2:requests[2].add(key)
          opts.append([fee,key])
       out.append(opts)
 return requests,M
def run(d):
 t=local.cpu();requests,M=prepare(d)
 s=prep.focus.source().decode().split('int main(int ac,char**av)')[0]
 c=(local.D/'price.cpp').read_text()
 src=(s+c).encode()
 prep.old.compile(d,src)
 m={}
 inp='\n'.join(' '.join(map(str,(*k,32)))for k in sorted(requests[2])).encode()
 z=sp.run([d/'scan','2'],input=inp,capture_output=True,check=True)
 for line in z.stdout.splitlines():
    u=tuple(map(int,line.split()))
    m[u[:10]]=32-u[10]
 r=[[[max(l,m.get(key,0))for l,key in opts]for opts in cell]for cell in M]
 check=dict(input=hash(inp),src=hash(src),out=hash(z.stdout),rows=r)
 file=HERE/'dualrare8.gz';cpu=local.cpu()-t
 print(Counter(sum([u for cell in r for u in cell],[])),cpu)
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=cpu)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(Path(d))
