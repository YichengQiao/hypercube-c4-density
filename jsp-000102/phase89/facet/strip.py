"""All partial prisms of the 100+108 branch with their mandatory links."""
from rect import *
def run(k,d):
 t=local.cpu()
 raw=prep.focus.source().decode().split('int main(int ac,char**av)')[0]+(HERE/'strip.inc').read_text()
 prep.old.compile(d,raw.encode())
 B,C,U,V,L,G,T=load(k,d)
 qv=json.load(gzip.open(HERE/f'list{k}-100.gz'))['checked']['rows']
 F=physical(k)
 groups={}
 for pos,(i,j,s,x,y,*W)in enumerate(qv):
    a=V[i][0];l=a.index(min(a[:5]))
    g=(i,tuple(split(F[j],s)))
    groups.setdefault(g,[]).append(pos)
 labels=sorted(set(z for i,w in groups for pair in L(V[i][0],V[i][0].index(min(V[i][0][:5])))for z in pair))
 assert all(gap(z)<=1 and z[4]in(13,14)for z in labels)
 rawdata=[]
 def add(values):rawdata.append(' '.join(map(str,values)))
 add([len(labels),*chain.from_iterable(labels)])
 records=[]
 for u,((i,w),js) in enumerate(groups.items()):
    _,j,s,x,y,*_=qv[js[0]]
    a=V[i][0];l=a.index(min(a[:5]))
    pairs=L(a,l)
    limit=43-min(qv[r][4]for r in js)
    add([u,len(pairs),a[l],limit,*chamber(F[j],l,s,0),*chamber(F[j],l,s,1),link(F[j],l,s)])
    for A,Z in pairs:add([labels.index(A),labels.index(Z),T[j,l,s,0,B.index(A)],T[j,l,s,1,B.index(Z)]])
    records.append([js,l,a[l],limit])
 inp='\n'.join(rawdata).encode()
 def lim():resource.setrlimit(resource.RLIMIT_CPU,(110,110))
 res=sp.run([d/'scan'],input=inp,capture_output=True,preexec_fn=lim)
 print(res.stderr[-220:],len(res.stdout),local.cpu()-t,flush=True)
 assert res.returncode==0
 z=dict(input=hash(inp),src=hash(raw.encode()),records=records,pairs=res.stdout.decode(),stats=res.stderr.decode())
 file=HERE/f'strip{k}.json.gz'
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=z,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert z==json.load(gzip.open(file))['checked']
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
