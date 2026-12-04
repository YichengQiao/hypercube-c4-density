"""D=57 on A. Repair distance fifteen and at most six deletions."""
from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'phase88/decision88.py').read_text()
s=s.replace('whole88','high89').replace('(7,6,5)','(6,5)')
s=s[:s.index('    if len(e)==1024:')]+s[s.index('    return r,heavy,C'):]
exec(s.replace('decision.json','slices.json'))
