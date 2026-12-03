"""Count distinct odd-family slot words from connected components of the hole boundary."""
from ledger import *
def components(h):
    unseen=set(range(64));out=[]
    while unseen:
        q=[min(unseen)];unseen.remove(q[0])
        for x in q:
            for i in range(6):
                y=x^(1<<i)
                if y in unseen and ((h>>x)^(h>>y))&1:
                    q.append(y);unseen.remove(y)
        out.append(q)
    return out
def run():
    start=cpu();tab=collections.Counter();by=collections.Counter();unmarked=label=frames=0
    for h,s,a,b,_,z in read(D/'odd.json.gz')['checked']['rows']:
        if s!=56:continue
        k=len(components(h));assert (a*b)%(2**k)==0
        n=a*b//2**k;unmarked+=n;frames+=a*b//2;label+=n*(46080//z)
        tab[n]+=1;by[k]+=1
    v=dict(occupancies_in_mask_frames=unmarked,graphs_in_mask_frames=frames,labelled_mask_and_trit=label,
           by_words=sorted([k,q]for k,q in tab.items()),by_components=sorted([k,q]for k,q in by.items()))
    f=D/'trit-count.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=v,cpu_s=cpu()-start),indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==v
    print(v)
if __name__=='__main__':run()
