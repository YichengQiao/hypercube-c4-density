"""Check input attribution and count coherent admissible cost vectors on the open part."""
from pass1 import *
def tests(d):
 head,rows,m,L=start(d,True)
 ledger={}; stocks=[]
 s=source().replace(b'<<"\\n";\n }',b'<<endl;\n }')
 for k,n in enumerate([4014,2084,218]):
    ix=[j for j,r in rows.items()if min(2,(43-sum(r[6:10]))//2)==k]
    out=json.load(gzip.open(HERE/('batch%d.json.gz'%k)))
    rec=out['checked']
    raw=' '.join(map(str,[*head,len(ix),*it.chain.from_iterable(rows[j]for j in ix)]))
    assert hashlib.sha256(raw.encode()).hexdigest()==rec['input_sha256']
    assert hashlib.sha256(s).hexdigest()==rec['source_sha256']
    assert rec['limit']==LIMIT and rec['rc']==(-9 if k==2 else 0)
    assert [r[0]for r in rec['rows']]==ix[:n]
    for j,f,g,c,y in rec['rows']:
        assert y in [0,2] and (c>LIMIT)==(y==2) and c<=LIMIT+1 and g==0
        assert j not in ledger
        ledger[j]=y
    stocks.append([len(ix),n,sum(r[-1]==0 for r in rec['rows'])])
 for j in json.loads((HERE/'pilot.json').read_text())['checked']['sample']:assert ledger[j]==0
 unclosed={j:rows[j][0]for j in rows if ledger.get(j)!=0}
 pairs=[sum(v>>i&1 for v in unclosed.values())for i in range(4)]
 counts=Counter()
 for j,v in unclosed.items():
    low=rows[j][6:10]; t=43-sum(low)
    labels=[[z[q]for z,q in zip(L[k],m[j][:4])]for i,k in enumerate(IDS)if v>>i&1]
    for ex in it.product(range(t+1),repeat=4):
        if sum(ex)>t:continue
        c=tuple(a+b for a,b in zip(low,ex))
        delta=min(sum(max(a,b)for a,b in zip(c,bounds))-sum(c)for bounds in labels)
        counts['all']+=1
        if sum(c)+delta>43:counts['impossible']+=1
        elif delta>0:counts['reduced_slack']+=1
 other=[set(map(int,r.split()[1:]))for i,r in enumerate(gzip.open(D/'remaining.txt.gz'))if i not in (*IDS,51,52,69,70)]
 remaining=[sum(map(len,other))+sum(pairs),len(set(unclosed).union(*other))]
 return dict(remaining_q5_pairs_arrays=remaining,groups=stocks,open_rows=[[j,k,ledger.get(j,3)]for j,k in unclosed.items()],open_per_class=pairs,
             open_total=sum(pairs),cost_vectors=counts)
if __name__=='__main__':
 t=cpu()
 with tempfile.TemporaryDirectory()as d:r=tests(Path(d))
 z=HERE/'summary.json';data=json.dumps(r,indent=1)+'\n'
 if '--record'in sys.argv:z.write_text(data)
 else:assert z.read_text()==data
 print(len(r.pop('open_rows')),r,cpu()-t)
