"""One vertical edit at minimum 13, keeping smallest horizontal length."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
UP=D.parents[1]/'phase89/single11'
s=(UP/'geo.py').read_text()
for a,b in [('==11','==13'),('-11)/2','-13)/2'),
            ('deficit(11-rem)','deficit(13-rem)'),('deficit(5-rem)','deficit(7-rem)'),
            ("'bound.x[i]=11'","'bound.x[i]=13'"),("'n==3'","'n==2'"),
            ("'k>=5-n'","'k>=4-n'"),("'n-2-3*z'","'n-1-3*z'"),
            ("'m-2-z'","'m-1-z'"),('extra<=4','extra<=5'),('46-b','44-b')]:
    assert a in s,a
    s=s.replace(a,b)
s=s.replace("    if 'CONTROL' in sys.argv:return s", """    if 'CONTROL' in sys.argv:return s
    s=replace(s,'n==2||k==4?3:4','n==2||k>=3?3:4')
    s=replace(s,'if(k<=2 && k>=4-n)','if(k<=2 && k>=4-n && !(k==0&&n==4&&need==6))')
""")
exec(s)
