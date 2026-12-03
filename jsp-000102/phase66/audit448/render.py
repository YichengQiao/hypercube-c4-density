"""Render grouped raw price terms and independent physical-site maxima for Lean."""
from check import D,G,roots,even,missing_domains
from collections import defaultdict
import json,sys
def data(label):
    z=json.loads((G/f'price-{label}.json').read_text());dom=missing_domains()
    grouped=defaultdict(list); idx={'axis':0,'omit':1,'clique':2,'stars':3,'full':4}
    for tag,m,anchor,w in z['prices']:grouped[idx[tag],m].append((anchor,w))
    scores=[]
    for v in even:
        agg=[]
        for (g,m),terms in grouped.items():
            local=[w for b,w in terms if g==0 or (v&(m if g==1 else (255-m)))==b]
            if local:agg.append((g,m,sum(local)))
        vals=[]
        for missing in dom[v]:
            local=0
            for g,m,a in agg:
                d=(m&missing).bit_count()
                value=(int(d==0) if g in (0,2,4) else (int(missing.bit_count()==2 and d==1) if g==1 else (6-d)*(5-d)*(4-d)//6-int(d==0)))
                local+=a*value
            vals.append(local)
        scores.append(max(vals))
    text='import StarPrice66\nnamespace StarPrice66.T'+label+'\nopen StarPrice66\nset_option maxRecDepth 150000\nset_option maxHeartbeats 24000000\n'
    groups=[]
    for j,((g,m),ls) in enumerate(sorted(grouped.items())):
        text+=f'private def t{j} : Group := ({g},{m},['+', '.join(f'({b},{w})' for b,w in ls)+'])\n'
        groups.append('t'+str(j))
    text+='def groups : List Group := ['+', '.join(groups)+']\n'
    text+='def demands : Array Nat := #'+str(z['demands'])+'\n'
    text+='def losses : List (Nat × Nat) := '+str([(255-(1<<i)-(1<<j),(a<<i)|(b<<j)) for i,j,a,b in z['loss']])+'\n'
    text+='def maxima : List Int := '+str(scores)+'\n'
    bound=sum(scores);req=bound+z['gap'];n=lambda i:str(i) if i>=0 else '('+str(i)+')'
    text+=f'theorem numerical : numeric groups demands losses maxima {n(req)} {n(bound)} = true := by decide +kernel\n'
    text+='theorem packed_sites : test groups maxima = true := by decide +kernel\n'
    if label=='31':
        value=n(scores[even.index(3)])
        text+=f'theorem direct_site : directMax groups 3 = {value} := by decide +kernel\n'
        text+='#print axioms direct_site\n'
    text+='#print axioms numerical\n#print axioms packed_sites\nend StarPrice66.T'+label+'\n'
    return text
if __name__=='__main__':
    for label in ('01','10','13','22','31'):
        path=D/f'Tariff{label}.lean';raw=data(label)
        if '--write' in sys.argv:path.write_text(raw,encoding='utf-8')
        else:assert path.read_text(encoding='utf-8')==raw
