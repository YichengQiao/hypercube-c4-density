from pathlib import Path
s=(Path(__file__).resolve().parents[2]/'phase85/one/geo.py').read_text()
for a,b in [('56-a','58-a'),('==114','==118'),('57>','59>'),('==57','==59'),
 ('(26,28,30)','(26,28,30,32)'),('a<=26','a<=28'),
 ("'==118'))","'==118').replace('a<=26','a<=28'))")]:
    assert a in s
    s=s.replace(a,b)
exec(s)
