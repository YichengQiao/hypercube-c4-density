from find import *
import gzip,sys
def run():
    t=cpu();w=gzip.decompress((D/'sample.json.gz').read_bytes())
    pairs=[(x+z,x+z+(1<<i)) for x in range(64) for i in range(6) if not(x>>i&1) for z in [0,64]]
    rows=[];tab=D/'mixed.edges'
    for h,n,_,v,w in json.loads(w)['checked']:
        if v is not True:continue
        G=[e for i,e in enumerate(pairs)if int(w,16)>>i&1]+[(x,x+64)for x in range(64)if not int(h,16)>>x&1]
        raw=''.join(f'{x} {y}\n' for x,y in sorted(G)).encode()
        s=audit(raw);assert s['edges']==299 and min(s['blocks'])>0
        if s['squares'][2]:
            if '--record'in sys.argv:tab.write_bytes(raw)
            else:assert tab.read_bytes()==raw
        rows.append(s)
    # Known nonmaximal control obtained by deleting a selected crossing.
    q=audit((D.parents[1]/'phase71/column/q7-299.edges').read_bytes())
    assert q['blocks'].count(0)==1 and q['squares'][2]==6
    ans=dict(rows=rows,nonmaximal=q)
    f=D/'mixed.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=ans,cpu_s=cpu()-t),indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==ans
    print(audit(tab.read_bytes()))
if __name__=='__main__':run()
