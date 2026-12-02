"""Find the greatest number of jointly consistent restrictions."""
from pathlib import Path
import json,sys,time
HERE=Path(__file__).resolve().parent

def options(root,cells):
    rows=[]
    for c,(cell,domain) in enumerate(zip(cells,root['options'])):
        pos=cell['vertices'];mask=sum(1<<v for v in pos)
        for local in domain:
            on=sum(1<<v for i,v in enumerate(pos) if local>>i&1)
            rows.append((c,mask,on))
    return rows

def graph(rows):
    adj=[0]*len(rows)
    for j,(c,m,v) in enumerate(rows):
        for i in range(j):
            d,n,w=rows[i]
            if c!=d and not ((v^w)&m&n):
                adj[i]|=1<<j;adj[j]|=1<<i
    return adj

def maximize(rows):
    raw=graph(rows)
    rows=[rows[i] for i in sorted(range(len(rows)),key=lambda v:(-raw[v].bit_count(),v))]
    adj=graph(rows);best=[];nodes=0
    def colours(pool):
        order=[];bounds=[];color=0
        while pool:
            color+=1;available=pool
            while available:
                b=available&-available;v=b.bit_length()-1
                available^=b;pool^=b;available&=~adj[v]
                order.append(v);bounds.append(color)
        return order,bounds
    def search(pool,chosen):
        nonlocal nodes,best
        nodes+=1
        if len(chosen)>len(best):best=chosen[:]
        order,bounds=colours(pool)
        for v,k in zip(reversed(order),reversed(bounds)):
            if k+len(chosen)<=len(best):return
            search(pool&adj[v],chosen+[v]);pool^=1<<v
    search((1<<len(rows))-1,[])
    union=0
    for v in best:union|=rows[v][2]
    assert len({c for c,m,w in rows if (union&m)==w})==len(best)
    return dict(maximum=len(best),assignment=hex(union),nodes=nodes,option_count=len(rows))

def main():
    data=json.loads((HERE/'domains.json').read_bytes());results=[]
    start=time.process_time()
    for i,root in enumerate(data['roots']):
        ans=maximize(options(root,data['cells']));results.append(ans)
        print(i,ans,round(time.process_time()-start,3),flush=True)
        if '--first' in sys.argv:return
    dest=HERE/'maxima.json'
    if '--record' in sys.argv:dest.write_text(json.dumps(results,indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())==results
if __name__=='__main__':main()
