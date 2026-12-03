"""Select exact mandatory-site rows with at least three even ordinary quotas."""
from joins import stamp
from pilot import *
import sys
def main(inp,out,record):
    t=time.process_time()
    assert stamp(inp)==read(D/'joins0-421.json')['checked']['files']['core']
    c=collections.Counter();sizes=collections.Counter()
    with inp.open('rb')as f,out.open('wb')as g:
        for s in f:
            if sum(s[-2-3*i]%2==0 for i in range(6))<3:continue
            row=list(map(int,s.split()));q=tuple(sorted(row[13:]))
            assert sum(v%2==0 for v in q)>=3
            g.write(s);c[q]+=1;sizes[row[6].bit_count()+row[12].bit_count()]+=1
    assert sum(c.values())==17543
    ck=dict(file=stamp(out),spectra=[[*q,v]for q,v in sorted(c.items())],sizes=sorted([i,n]for i,n in sizes.items()))
    z=dict(checked=ck,cpu_s=time.process_time()-t)
    lock=D/'tri.json'
    if record:lock.write_text(json.dumps(z,indent=1)+'\n')
    assert read(lock)['checked']==ck
    print(z)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]),'--record'in sys.argv)
