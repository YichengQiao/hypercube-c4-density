"""Direct alignment feasibility and counts of unpruned cost vectors."""
from links import *
from math import comb
def main(d):
 head,rows,m,L=old.start(d,True)
 ex=[set(map(int,r.split()[1:]))for r in gzip.open(old.D/'remaining.txt.gz')]
 comp=json.load(gzip.open(old.D.parent/'components.json.gz'))['checked']['components']
 F=old.neighbors.graph()
 out=[]
 for a in comp:
    ids=a['component']
    x=old.reduce(old.and_,(F[i]for i in ids))
    eligible=set.union(*(ex[i]for i in ids))
    cell,links=old.chart(x)
    valid=all(any(old.chart(F[i])[0][k]==cell[k]for i in ids)for k in range(4))
    r=dict(component=ids,arrays=len(eligible),removed=301-x.bit_count(),direct_prices_valid=valid)
    if valid:
        rates=[{q:min(L[i][k][q]for i in ids)for q in L[0][0]} for k in range(4)]
        c=old.Counter((max(m[j][5]),43-sum(t[v]for v,t in zip(m[j][:4],rates)))for j in eligible)
        r.update(gap1=sum(comb(t+4,4)*n for (g,t),n in c.items()if g==1),
                 gap2=sum(comb(t+4,4)*n for (g,t),n in c.items()if g==2),maxslack=max(t for g,t in c))
    out.append(r)
    print(r)
 path=HERE/'components.json'
 if '--record'in sys.argv:path.write_text(json.dumps(out,indent=1)+'\n')
 else:assert json.loads(path.read_text())==out
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:main(Path(d))
