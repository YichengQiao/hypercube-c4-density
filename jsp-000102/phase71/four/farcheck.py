"""Independent split and exact heavy-placement check against the frozen far table."""
from scan71 import *
import resource
t=cpu();path=J/'phase70/adj/far4.json.gz'
rows=read(path)['checked']['rows']
data=[str(len(rows))]+[' '.join(map(str,r))for r in rows]
for n in (131,132):
    data+=[' '.join(map(str,[n,*r[:6]]))for r in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']]
with tempfile.TemporaryDirectory()as d:
    x=Path(d)/'run'
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'farcheck.cpp','-o',x],check=True)
    nums=list(map(int,subprocess.check_output([x],input='\n'.join(data).encode(),timeout=75).split()))
fields='templates132 highC low_pairs quotas C23 low_both high_both distinct_low distinct_live distinct_in_input'.split()
ck=dict(far_sha=sha(path.read_bytes()),**dict(zip(fields,nums,strict=True)))
print(ck,'CPU',cpu()-t)
verify(D/'farcheck.json.gz',ck,cpu()-t,'--record'in sys.argv)
