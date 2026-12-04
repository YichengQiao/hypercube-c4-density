"""Bounded A trials with the minimum-incidence bound of phase 89."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'phase88/whole88.py').read_text()
s=s.replace("row in [(38,40,41,41,43,43)", "row in [(38,41,41,42,42,42),(38,41,41,41,42,43),(38,40,41,41,43,43)").replace("len(dist)==1440","len(dist)==1620")
s=s.replace("('all57',57,None),('57',57,57),('rest',59,None)","('fullA',57,None)").replace('conf_budget(100000)','conf_budget(250000)')
assert 'ge(c,cross,9 if' in s
exec(s.replace('ge(c,cross,9 if','ge(c,cross,13 if').replace('whole.json','fullA.json'))
