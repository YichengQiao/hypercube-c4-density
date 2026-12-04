"""Bounded A trials with the minimum-incidence bound of phase 89."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'phase88/whole88.py').read_text()
assert 'ge(c,cross,9 if' in s
exec(s.replace('ge(c,cross,9 if','ge(c,cross,13 if').replace('whole.json','high.json'))
