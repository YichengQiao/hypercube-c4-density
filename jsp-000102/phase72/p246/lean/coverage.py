"""Check that the terminal order covers every one of the 33,552 incoming charts once."""
from build import *
from collections import Counter
def main():
    start=cpu()
    gs=groups()
    packets=catalogue()
    targets={(i,k): (h,q) for i,(h,qs)in enumerate(gs)for k,q in enumerate(qs)}
    assert len(targets)==33552 and len(gs)==3518
    seen=set();types=Counter();blocks=Counter();proof_bytes=0
    digest0=hashlib.sha256()
    for ix,(bank,key,(h,qs),words,cnf,proof,size,_) in enumerate(packets):
        ids=[tuple(key)]if isinstance(key,list)else [(key,d)for d in range(len(qs))]
        for pair,q in zip(ids,qs,strict=True):
            assert pair not in seen and targets[pair]==(h,q) and sum(q)==246
            seen.add(pair)
        types[bank]+=1;blocks[bank]+=len(words or ());proof_bytes+=size
        x=[ix,bank,key,hex(h),qs,words,cnf,proof]
        digest0.update(json.dumps(x,separators=(',',':')).encode()+b'\n')
    assert seen==set(targets)
    r=dict(charts=len(seen),masks=len(gs),packets=len(packets),counts=dict(types),
           supplied_words=dict(blocks),drat_bytes=proof_bytes,manifest_sha256=digest0.hexdigest())
    f=D/'coverage.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=r,cpu_s=cpu()-start),indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==r
    print(r)
if __name__=='__main__':main()
