"""Two physical checks by exhaustive subset search, without the cut formula."""
import itertools,json,time,sys
from pathlib import Path
d=Path(__file__).resolve().parent
def star(x):
    return sum(1<<(8*(x&~(1<<j))+j) for j in range(8))
def bits(a):
    while a:
        yield (a&-a).bit_length()-1
        a^=a&-a
faces=[sum(1<<e for e in (8*v+j,8*v+k,8*(v^(1<<k))+j,8*(v^(1<<j))+k))
       for v in range(256)for j,k in itertools.combinations(range(8),2)if v&(1<<j|1<<k)==0]
def test(E,verdict):
    word=sum(1<<e for e in E)
    D=[f for f in faces if (word&f).bit_count()%2]
    assert len(D)==53
    incident=[0]*2048
    for f in D:
        for e in bits(f):incident[e]+=1
    bad=sum(1<<e for e,u in enumerate(incident)if u>4)
    assert max(incident[e]for e in E)==4
    v=[x for x in range(256)if word&star(x)]
    s={x:star(x)for x in v}
    tied=moved=0;first=None
    for k in range(1,6):
        for S in itertools.combinations(v,k):
            a=word
            for x in S:a^=s[x]
            assert a.bit_count()>=15
            if a.bit_count()>15:continue
            tied+=1
            if a&bad:
                moved+=1
                if first is None:first=list(S)
    assert (moved!=0)==(verdict==2)
    return dict(word=E,tied=tied,lower=moved,example=first)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    t=time.process_time()
    x=[test([0,9,10,13,69,133,197,259,260,267,268,270,326,390,454],0),
       test([1,11,18,22,23,27,64,78,79,94,95,1100,1101,1116,1117],2)]
    f=d/'tie.json'
    if '--record' in sys.argv:f.write_text(json.dumps(x,indent=2)+'\n')
    assert json.loads(f.read_bytes())==x
    print(x,time.process_time()-t)
