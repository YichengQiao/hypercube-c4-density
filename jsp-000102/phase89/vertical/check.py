from pathlib import Path
src=(Path(__file__).resolve().parents[2]/'phase88/arms/check.py').read_text()
for old,new in [
  ("'large','15'","'large','14','15'"),("'25','26','35'","'24','34','25','26','35'"),
  ('independent-', 'audit-'),("p['checked'][1][0]","p['checked'][2][0]"),
  ("a[3]if name=='large'else a[-1]","a[-1]"),
  ("assert src==sum(p['checked'][1][-2:])",
   "assert src==p['checked'][1] and src+sum(u[3] for u in p['checked'][0].values())==sum(p['checked'][2][-2:])")]:
    assert old in src
    src=src.replace(old,new)
exec(src)
