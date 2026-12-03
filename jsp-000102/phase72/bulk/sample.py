from pathlib import Path
import sys,argparse,json,gzip
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'colors'))
def rows(n):
    from count import entries
    keys=[(d,1<<((x&((1<<d)-1))|((x>>(d+1))<<d))) for x in range(64) for d in range(6) if not (x>>d&1)]
    for h,w in entries()[:n]:
        a=[0]*12
        for d,m in keys:
            if w&1:a[d]|=m
            if w&2:a[d+6]|=m
            w>>=2
        q=[a[d].bit_count()+a[d+6].bit_count() for d in range(6)]
        assert not w and sum(q)==246 and h.bit_count()==12
        yield h,*a,*q
def bank():
    src=D.parents[1]/'phase64/census/atlas132.json.gz'
    for r in json.load(gzip.open(src))['graphs']:yield r[:7]
if __name__=='__main__':
    for r in (bank() if sys.argv[1]=='bank'else rows(int(sys.argv[1]))):print(*r)
