"""Check colour-parity selection and physical orbit disjointness on the 560 selected syndromes."""
from collections import Counter
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import sys
import time
from sweep import HERE,MAN,PHASE,common

def audit():
    start=time.process_time()
    sys.path.insert(0,str(PHASE))
    from canonical_key import key
    full=json.loads(MAN.read_bytes())
    ids,_=common()
    previous={r['row'] for r in json.loads((PHASE/'cover/independent.json').read_bytes())['rows']}
    cohort=set(ids)
    assert not cohort&previous and 401 not in previous|cohort
    universe=previous|cohort|{401}
    assert len(universe)==560
    raw=gzip.decompress((PHASE.parent/'phase56/ledger/remaining.txt.gz').read_bytes()).splitlines()
    signatures={}
    images=[]
    for i in sorted(universe):
        word=[divmod(int(code),8) for code in raw[i].split()]
        pairs=[(x,x^(1<<d)) for x,d in word]
        sig,(shift,order)=key(pairs)
        # Independently normalize the *vertices* first. For each of the seven squares
        # incident to each switch, toggle the physical face address at its least vertex.
        translate=[sum((((x^shift)>>d)&1)<<j for j,d in enumerate(order)) for x in range(256)]
        assert len(set(translate))==256
        z=set()
        for x,y in pairs:
            a,b=translate[x],translate[y];axis=a^b
            assert axis.bit_count()==1
            for d in range(8):
                other=1<<d
                if other==axis:continue
                key2=(min(a,b,a^other,b^other)<<8)|(axis|other)
                z.symmetric_difference_update({key2})
        assert len(z)==53 and tuple(sorted(z))==sig
        assert sig not in signatures,(i,signatures.get(sig))
        signatures[sig]=i
        images.append(f'{i} '+','.join(map(str,sig))+'\n')
    bins={k:{e['row'] for e in full['cases'] if e['status']==k} for k in ('SAT','UNSAT','UNKNOWN')}
    remainder=set(full['unprocessed_indices'])
    parts=[previous,{401},*bins.values(),remainder]
    assert sum(map(len,parts))==len(set.union(*parts))==560
    return dict(canonical_signature_sha256=hashlib.sha256(''.join(images).encode()).hexdigest(),
                distinct_physical_orbits=len(signatures),ledger_total=len(raw),a_parity_compatible=len(universe),
                prior_four_transversal=sorted(previous),prior_physical_lean=[401],
                drat_excluded=sorted(bins['UNSAT']),locally_satisfiable=sorted(bins['SAT']),
                capped=sorted(bins['UNKNOWN']),unprocessed=sorted(remainder),
                left_by_these_proofs=sorted(bins['SAT']|bins['UNKNOWN']|remainder),
                cpu_seconds=round(time.process_time()-start,4))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--save',action='store_true')
    a=p.parse_args(); result=audit();file=HERE/'intersections.json'
    if a.save:file.write_text(json.dumps(result,indent=1)+'\n')
    expected=json.loads(file.read_bytes())
    assert all(result[k]==v for k,v in expected.items() if k!='cpu_seconds')
    print(len(result['drat_excluded']),len(result['locally_satisfiable']),len(result['capped']),
          len(result['unprocessed']),result['distinct_physical_orbits'],result['cpu_seconds'])
