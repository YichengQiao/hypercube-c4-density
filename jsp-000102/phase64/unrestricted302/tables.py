from pathlib import Path
import gzip,json,sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'census'))
from conditions import charts,forms

def tables():
    prices={r[0]:r[1:] for r in json.loads(gzip.decompress((P.parent/'census/conditional-prices.json.gz').read_bytes()))}
    roots=json.loads((P.parent/'census/facet302.json').read_bytes())['classes']
    rows=[]
    for g in roots:
        cube=[]
        for target,cells in charts(g[:7]):
            ch=[]
            for mask,k,j in cells:
                bits=[x for x in range(64) if mask>>x&1]
                values=[prices[k][h] for h in forms()[j][1]]
                assert len(bits)==8 and all(values[x]<=values[x|1<<i] for x in range(256) for i in range(8))
                ch.append((mask,bits,values))
            assert sum(mask for mask,b,v in ch)==2**64-1
            cube.append((target,ch))
        rows.append(cube)
    return rows

def raw_scores(chart,h):
    return [sum(row[sum((h>>x&1)<<j for j,x in enumerate(bits))] for mask,bits,row in cells)-req for req,cells in chart]

def cap(chart):
    maxima=[]
    for required,cells in chart:
        dp=[0]+[-10000]*14
        for mask,bits,row in cells:
            group=[max(value for h,value in enumerate(row) if h.bit_count()==b) for b in range(9)]
            dp=[max(dp[j-k]+group[k] for k in range(min(j,8)+1)) for j in range(15)]
        maxima.append(dp[14]-required+85)
    return min(maxima)
