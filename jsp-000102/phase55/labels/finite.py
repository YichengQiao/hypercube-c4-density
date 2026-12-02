"""Finite collision correction for the differing-axis witness frequency."""
import argparse, json
from fractions import Fraction as F
from seven import DEN,BASE,HERE

def check():
    table=json.loads((HERE.parents[1]/'phase32/finite_audit/receipt.json').read_bytes())['checked']
    assert table['certified_exterior_cap']==BASE
    face,vertex,edge,three=map(F,table['finite_coefficients'])
    assert min(face,vertex,edge,three)>=0
    def gap(n):
        assert n>=7
        return face/(n-3)+(vertex*(4*n-6)+edge*(3*n-5))/((n-2)*(n-3))+three/(n-4)
    slope=F(json.loads((HERE/'seven.json').read_bytes())['slope'])
    def first(target,rate):
        def bound(n): return F(BASE,DEN)+slope*rate+gap(n)
        l,u=6,7
        assert F(BASE,DEN)+slope*rate<target
        while bound(u)>=target:u*=2
        while u-l>1:
            m=(l+u)//2
            if bound(m)>=target:l=m
            else:u=m
        assert bound(u)<target<=bound(u-1)
        return dict(density=str(target),max_conflict=str(rate),dimension=u,at=str(bound(u)),before=str(bound(u-1)))
    cutoffs=[first(F(p),F(b)) for p,b in [('0.591',0),('0.5909',0),('0.590881',0),('0.5909','0.01'),('0.59089','0.005')]]
    return dict(coefficients=list(map(str,(face,vertex,edge,three))),thresholds=cutoffs)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--save',action='store_true');o=ap.parse_args()
    result=check();path=HERE/'finite.json'
    if o.save:path.write_text(json.dumps(result,indent=1)+'\n')
    assert result==json.loads(path.read_bytes())
    print([(row['density'],row['max_conflict'],row['dimension']) for row in result['thresholds']])
