"""Unfinished or capped arrays remain unknown. --record saves named budget groups."""
from pilot import *
def start(d,more=False):
 for p,v in json.load(gzip.open(D/'tables.json.gz')).items():(d/p).write_text(v)
 m,L,eligible=ledger.calc(d)
 S={i:set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(D/'remaining.txt.gz'))if i in IDS}
 assert all(S[i]<=set(eligible[i])for i in IDS)
 book=list(L[0][0]); index={x:i for i,x in enumerate(book)}
 P=sorted(set.union(*S.values()))
 words=neighbors.graph()
 F={i:words[i]for i in IDS}
 F[-1]=reduce(and_,F.values())
 charts={i:chart(f)for i,f in F.items()}
 for i in IDS: assert charts[i][0]==list(data())[i]
 for a,c in enumerate(charts[-1][0]):assert any(c==charts[i][0][a]for i in IDS)
 rates=[{q:min(L[i][a][q]for i in IDS)for q in book}for a in range(4)]
 head=[len(book),*it.chain.from_iterable(book),-1]
 for h in (-1,*IDS):
    c,l=charts[h];head.extend(it.chain.from_iterable(c));head.extend(l)
 rows={}
 for j in P:
    allow=sum((j in S[h])<<r for r,h in enumerate(IDS))
    low=[r[q]for r,q in zip(rates,m[j][:4])]
    rows[j]=[allow,j,*(index[x]for x in m[j][:4]),*low,*m[j][-1]]
 return (head,rows,m,L) if more else (head,rows,m)

def compile(d,s):
 sp.run(['g++','-std=c++20','-O3','-march=native','-I'+str(A),'-I'+str(D),'-x','c++','-','-o',d/'scan'],input=s,check=True)
def measure(d,head,rows,ix,limit,budget,label):
 t0=cpu();w=time.monotonic()
 pack=[*head,len(ix),*it.chain.from_iterable(rows[j]for j in ix)]
 raw=' '.join(map(str,pack))
 def caps():
    resource.setrlimit(resource.RLIMIT_CPU,(budget,budget))
    resource.setrlimit(resource.RLIMIT_AS,(2350<<20,2350<<20))
 x=sp.run([d/'scan','2',str(limit)],capture_output=True,text=True,input=raw,preexec_fn=caps)
 z=[list(map(int,line.split()))for line in x.stdout.splitlines()]
 assert [r[0]for r in z]==ix[:len(z)] and all(len(r)==5 for r in z)
 assert len(z)==len(ix) or x.returncode
 timing=x.stderr.splitlines(); tm=None
 if not x.returncode:tm=list(map(float,timing.pop().split()[1:]))
 check=dict(rows=z,bank=timing,input_sha256=hashlib.sha256(raw.encode()).hexdigest(),limit=limit,rc=x.returncode)
 out=dict(checked=check,setup_search_cpu=tm,cpu=cpu()-t0,wall=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 print(label,tm,'status',Counter(r[-1]for r in z),len(z),'of',len(ix),'nodes',sum(r[-2] for r in z),'cpu',out['cpu'],'rss',out['peak_kib'],flush=True)
 return out
def save(path,out):
 if '--record'in sys.argv:path.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
 else:
    ref=json.load(gzip.open(path))['checked']
    got=out['checked'].copy()
    if ref['rc']==-9:
        # The sealed prefix ended at a CPU cap. Compare exactly the recorded
        # prefix; even a successful replay of extra rows cannot alter its scope.
        assert got['rc']==0
        got['rows']=got['rows'][:len(ref['rows'])]
        got['rc']=-9
    assert ref==got
def allgroups(d):
 t=cpu()
 head,rows,m=start(d)
 s=source().replace(b'<<"\\n";\n }',b'<<endl;\n }')
 compile(d,s)
 groups=defaultdict(list)
 for j,row in rows.items():
    y=43-sum(row[6:10]); groups[min(2,y//2)].append(j)
 print('groups', {k:len(g)for k,g in groups.items()},flush=True)
 for k,ix in sorted(groups.items()):
    budget=max(1,int(188+t-cpu())) if '--record' in sys.argv else 600
    out=measure(d,head,rows,ix,LIMIT,budget,k)
    out['checked']['source_sha256']=hashlib.sha256(s).hexdigest()
    out['cumulative_cpu']=cpu()-t
    save(HERE/('batch%d.json.gz'%k),out)
    if out['checked']['rc']: break
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:allgroups(Path(d))
