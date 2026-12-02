"""Rooted gluing of the twelve eligible sides of a seven-cube."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import itertools,json,sys,time,resource
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/'phase54/opposite'))
import independent as old

@lru_cache(None)
def sections(n):
    return [part for i in range(n) for part in old.geometry(n,(i,))]

def restrictions(data,dimension):
    return {int(w,16):{(int(a,16),int(b,16)) for a,b in pairs}
            for w,pairs in data[str(dimension)]['domains'].items()}

def options(root,n,domains):
    tables=[]
    for vs,es in sections(n):
        mask=sum(1<<x for x in vs)+(sum(1<<e for e in es)<<(1<<n))
        pairs=domains[old.read(root,es)]
        choices={old.lift(v,vs)|(old.lift(t,es)<<(1<<n)) for v,t in pairs}
        tables.append((mask,choices))
    return tables

def join(tables):
    live={0}; known=0; sizes=[]; order=sorted(range(len(tables)),key=lambda c:len(tables[c][1]))
    for j in order:
        mask,opts=tables[j]; overlap=mask&known
        by={}
        for o in opts:by.setdefault(o&overlap,[]).append(o)
        live={w|o for w in live for o in by.get(w&overlap,())}
        known|=mask; sizes.append(len(live))
    return live,sizes

def seven(data):
    d5=restrictions(data,5);d6=restrictions(data,6);out=[]
    for root,high in sorted(d6.items()):
        live,sizes=join(options(root,6,d5))
        known={v|(t<<64) for v,t in high}
        assert known<=live
        extra=live-known
        assert not extra
        out.append(dict(root=hex(root),known=len(known),join_sizes=sizes))
    return out

if __name__=='__main__':
    start=time.process_time();d=json.loads((J/'phase53/price/physical.json').read_bytes())
    rows=seven(d); eight=[];d6=restrictions(d,6)
    for word in d['words']:
        live,sizes=join(options(int(word,16),7,d6))
        assert not live
        eight.append(dict(bottom=word,join_sizes=sizes))
    result=dict(seven=rows,eight=eight)
    cost=dict(cpu_s=round(time.process_time()-start,3),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    file=HERE/'flat.json'
    if '--record' in sys.argv:file.write_text(json.dumps(dict(checked=result,cost=cost),indent=1)+'\n')
    else:assert result==json.loads(file.read_bytes())['checked']
    print(len(rows),sum(r['known'] for r in rows),[r['join_sizes'][-1] for r in eight],cost)
