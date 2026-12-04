from sweep91 import *
from collections import Counter
t=Path(sys.argv[1]);w=W(t)
zs=sorted(t.glob('p[0-9]*.gz'),key=lambda f:int(f.stem[1:]))
f=load(zs[-1]);r=f['checked'][2];q=dict(f['checked'][1])
print(len(r),Counter('wide' if not q[i]else 'leaf'if q[i][-2]else 'cap'for i in r))
p=lambda i:sorted(Counter(int(e)%8 for e in w[i].split()).values(),reverse=True)
print(Counter(p(i)[0]for i in r))
for i in r[:20]:print(i,p(i),q[i],w[i])
