"""A profile with conditional D=59 and 297-facet incidence cuts."""
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'phase89/fullA.py'
s=p.read_text().split('exec(s.replace')[0]
exec(s)
s=s.replace("('fullA',57,None)","('fullA',59,None)").replace('whole.json','fullA.json')
s=s.replace("d=57 if","d=59 if").replace("ge(c,cross,9 if","ge(c,cross,5 if")
s=s.replace("                remaining=", """                t=len(c.clauses)
                ge(c,cross,7)
                for row in range(t,len(c.clauses)):c.clauses[row]=cond+list(c.clauses[row])
                remaining=""")
s=s.replace("    W=c.add", """    ix={e:i for i,col in enumerate(cols) for e in col}
    pairs={}
    for face,b in zip(f,odd):
        key=tuple(sorted({ix[e]for e in face}))
        pairs.setdefault(key,[]).append(-b)
    for (i,j),bits in sorted(pairs.items()):
        v=(profile[i]+profile[j])%2
        if v:c.clauses.append(bits[:])
        while len(bits)>1:
            bits=[c.gate(bits[k:k+2],False)for k in range(0,len(bits),2)]
        c.clauses.append([bits[0] if v else -bits[0]])
    W=c.add""")
s=s.replace("('fullA',59,None)", "('D59',59,59),('D61plus',61,None)")
exec(s)
