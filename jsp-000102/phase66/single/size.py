"""Measure one real extension formula per residual slack class before sizing a new search."""
from collections import Counter
from pathlib import Path
import argparse,gzip,hashlib,json,resource,sys,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'affine'))
from strongcnf import stronger_formula,stronger_tables
from extension import dimacs

def main(save):
    begin=time.process_time()
    entries=[b.split() for b in gzip.decompress((D/'remaining.txt.gz').read_bytes()).splitlines()]
    hist=Counter(int(x[4]) for x in entries)
    labelled=Counter()
    for x in entries:labelled[int(x[4])]+=int(x[3])
    samples=[]
    for slack in sorted(hist):
        root,idx,mask,weight,_=next(x for x in entries if int(x[4])==slack)
        assert root==b'1'
        row=(mask.decode(),int(weight),slack,'0x0','0x0')
        maps,words=stronger_tables(1,[row],24)
        n,cs=stronger_formula(1,row,maps,words,24)
        b=dimacs(n,cs)
        samples.append(dict(slack=slack,orbits=hist[slack],labels=labelled[slack],row=int(idx),mask=mask.decode(),
                            variables=n,clauses=len(cs),bytes=len(b),sha256=hashlib.sha256(b).hexdigest()))
    data=dict(samples=samples,total_orbits=sum(hist.values()),total_labels=sum(labelled.values()))
    assert (data['total_orbits'],data['total_labels'])==(2007,3988)
    cost=dict(cpu_s=round(time.process_time()-begin,4),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    p=D/'sizes.json'
    if save:p.write_text(json.dumps(dict(checked=data,cost=cost),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==data
    print([(r['slack'],r['orbits'],r['variables'],r['clauses'],r['bytes']) for r in samples],cost)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--record',action='store_true');main(p.parse_args().record)
