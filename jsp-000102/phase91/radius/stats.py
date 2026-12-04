from price import *
from collections import Counter
t=Path(sys.argv[1]);G=json.load(gzip.open(D/'geometry.gz'))
print(Counter((v,len(w))for v,w in G['words']))
for f in sorted(t.glob('p*.gz')):
    cfg,rr,ids=json.load(gzip.open(f))['checked']
    rows=dict(rr)
    print(f,cfg,len(rr),len(ids),Counter(('wide'if not rows[j] else 'leaf'if rows[j][-2]>0 else 'time')for j in ids))
print([(i,rows[i])for i in ids[:10]],Counter((G['words'][j][0],len(G['words'][j][1]))for j in ids))
