from pathlib import Path
import gzip,json,sys,itertools
from collections import Counter
D=Path(__file__).resolve().parent
bank=D.parents[1]/'phase64/census/atlas132.json.gz'
rows=D.parent/'threecuts/base.json.gz'
def load(f):return json.loads(gzip.decompress(f.read_bytes()))
def triples(row):
    _,holes,edges,links=row
    for i,cost in enumerate(links):
        for x,k in zip([x for x in range(8) if not x>>i&1],cost):
            y=x|(1<<i)
            if edges[x]+edges[y]+32-holes[x]-holes[y]+k==132:
                yield (x,y),(holes[x],holes[y],edges[x],edges[y],k)
def build():
    cases={tuple(t) for i in [114,256,384] for _,t in triples(load(rows)[i])}
    result={t:[] for t in cases}
    for ix,g in enumerate(load(bank)['graphs']):
        for m in range(6):
            for j in range(6):
                if m==j:continue
                k=g[j].bit_count()
                for s in range(2):
                    count=[]
                    for p,z in enumerate(g[:6]):
                        if p==j:count.append(0);continue
                        mask=[0xAAAAAAAA,0xCCCCCCCC,0xF0F0F0F0,0xFF00FF00,0xFFFF0000][j-(p<j)]
                        count.append((z&(mask if s else ~mask)).bit_count())
                    t=(16-count[m],16-(g[m].bit_count()-count[m]),sum(count)-count[m],132-k-sum(count)-(g[m].bit_count()-count[m]),k)
                    if t in cases:result[t].append((ix,m,j,s))
    return result
if __name__=='__main__':
    R=build()
    for i in [114,256,384]:
        print(i,[(l,t,len(R[t]))for l,t in triples(load(rows)[i])])
