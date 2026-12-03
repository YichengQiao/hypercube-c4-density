"""Regenerate the eight restricted roots independently, with terminal split counts."""
from branch import *
from functools import lru_cache
from hashlib import sha256
def batch(roots_to_do,record=False):
    started=cost();tot=[]
    for root in roots_to_do:
        st=cost()
        if root!=17 or not record:
            output(root,record);allrows(root,record)
        rr=json.loads(gzip.decompress((D/f'reduce{root}.json.gz').read_bytes()))
        rows=json.loads((D/f'slack{root}.json').read_bytes())['checked']['remaining']
        wanted={(w,m,0) for j,hs,*_ in rows for _,g,cs in ts(root,int(hs,16),3) for w,m,p,mp in cs}
        tab,_=tables(wanted)
        outcome=core(root,[(r[0],r[1:]) for r in rows],tab);outcome=json.loads(json.dumps(outcome))
        resolved=[j for j,(v,_) in outcome if v];left=[j for j,(v,_) in outcome if not v]
        info=dict(root=root,labels=rr['checked']['input_labels'],classes=rr['checked']['input_orbits'],saturated=rr['checked']['gap_hist'],
                  after_sums=len(rr['checked']['survivors']),after_near=len(rows),split=outcome,remaining=left)
        fn=D/f'branches{root}.json'
        if record:fn.write_text(json.dumps(dict(checked=info,cost_s=round(cost()-st,4)),separators=(',',':'))+'\n')
        else:assert json.loads(fn.read_bytes())['checked']==info
        print('closed/remaining',root,len(resolved),left,'stage cpu',round(cost()-st,3),'total cpu',round(cost()-started,3),flush=True)
        tot.append(info)
        good_sums.cache_clear();ts.cache_clear()
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--roots',nargs='+',type=int,default=list(range(12,20)));p.add_argument('--record',action='store_true')
    o=p.parse_args();batch(o.roots,o.record)
