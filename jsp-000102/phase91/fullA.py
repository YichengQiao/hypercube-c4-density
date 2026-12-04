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
exec(s)
