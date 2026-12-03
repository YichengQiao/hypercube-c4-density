"""Regenerate the compact five-table kernel input; raw location auditing is in check.py."""
import json,ast,re,sys
from collections import defaultdict
from pathlib import Path
D=Path(__file__).resolve().parent
def source():
    text='import StarPrice66\nnamespace StarPrice66.FiveTotals\nset_option maxRecDepth 50000\n'
    req=[];upper=[]
    for i,tag in enumerate(('01','10','13','22','31')):
        c=json.loads((D.parent/'global'/f'price-{tag}.json').read_text())
        loss=set(tuple(z) for z in c['loss']);bins=defaultdict(int)
        for k,m,b,w in c['prices']:
            if k=='axis':v=85+3*(m==1)
            elif k=='omit':v=c['demands'][2*(m.bit_length()-1)+(b!=0)]
            elif k=='clique':assert w<=0;v=1
            else:
                a,j=[t for t in range(8) if not m>>t&1]
                z=sum(x&(255-m)==b for x in (0,15,240));l=(a,j,b>>a&1,b>>j&1) in loss
                if k=='stars':v=158-3*((z+1)//2+l)
                else:assert k=='full' and w<=0;v=z+(z%2)+2*l
            bins[v]+=w
        vals=ast.literal_eval(re.search(r'def maxima : List Int := (\[[^\n]*\])',(D/f'Tariff{tag}.lean').read_text(encoding='utf-8')).group(1))
        terms=sorted(bins.items());R=sum(v*w for v,w in terms);U=sum(vals);assert len(vals)==128 and R-U==c['gap']
        req.append(R);upper.append(U)
        text+=f'def r{i} : List (Int × Int) := '+str(terms)+'\n'
        text+=f'def b{i} : List Int := '+str(vals)+'\n'
    text+='def rows : List (List (Int × Int) × List Int) := [(r0,b0),(r1,b1),(r2,b2),(r3,b3),(r4,b4)]\n'
    text+='def sums (r : List (Int × Int) × List Int) : Int × Int := (((r.1.map (fun p => p.1*p.2)).sum),r.2.sum)\n'
    text+='theorem exact : rows.map sums = '+str(list(zip(req,upper)))+' := by decide +kernel\n'
    text+='theorem positive : (rows.map (fun r => (sums r).1 - (sums r).2)) = [9145,5425,971,5013,11094] := by decide +kernel\n'
    text+='#print axioms exact\n#print axioms positive\n#print axioms StarPrice66.weak_duality\nend StarPrice66.FiveTotals\n'
    return text
if __name__=='__main__':
    p=D/'FiveTotals66.lean';s=source()
    if '--write' in sys.argv:p.write_text(s,encoding='utf-8')
    else:assert p.read_text(encoding='utf-8')==s
