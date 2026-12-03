"""Discrete control for translation, all 4-4-4 triples through a chosen root, and heavy-axis roles."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json,time
HERE=Path(__file__).resolve().parent
def norm(a,b):
    def col(x,y,i):return (x>>i&1,y>>i&1)
    pi=[None]*8
    for q in ((0,0),(0,1),(1,0),(1,1)):
        source=[i for i in range(8) if col(a,b,i)==q]
        target=[i for i in range(8) if col(15,51,i)==q]
        assert len(source)==len(target)==2
        for old,new in zip(source,target):pi[old]=new
    return pi
def perm(x,pi):return sum((x>>i&1)<<j for i,j in enumerate(pi))
def run():
    pairs=Counter();ordered=0;heavy=Counter()
    wt4=[x for x in range(256) if x.bit_count()==4]
    for a in wt4:
        for b in wt4:
            if (a^b).bit_count()!=4:continue
            pi=norm(a,b);assert sorted(pi)==list(range(8))
            assert perm(a,pi)==15 and perm(b,pi)==51 and perm(a&b,pi)==3
            unchanging=(~(a|b))&255
            assert unchanging.bit_count()==2 and perm(unchanging,pi)==192
            ordered+=1;pairs[unchanging]+=1
            for marked in range(8):
                d=[85]*8;d[pi[marked]]=88;heavy[d[6]+d[7]]+=1
    assert ordered==2520 and len(pairs)==28 and set(pairs.values())=={90}
    # Translation of the chosen first vertex preserves each physical axis and every square.
    for t in range(256):
        for i,j in combinations(range(8),2):
            s=1<<i;u=1<<j
            assert {(t^v) for v in (0,s,u,s^u)}=={t,t^s,t^u,(t^s)^u}
    return dict(ordered_relative=ordered,absolute_unordered=256*ordered//6,common_pairs=28,
                common_pair_multiplicity=90,sums=dict(sorted((str(k),v) for k,v in heavy.items())))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args()
    st=time.process_time();q=run();t=round(time.process_time()-st,3);f=HERE/'isometry.json'
    if a.record:f.write_text(json.dumps(dict(checked=q,cpu_s=t),indent=1)+'\n')
    else:assert q==json.loads(f.read_bytes())['checked']
    print(q,t)

