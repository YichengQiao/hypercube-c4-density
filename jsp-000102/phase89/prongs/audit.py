from solve import *
s=(V/'independent.py').read_text().split('def test')[0]
for a,b in [("'h+need!=50')","'h+need!=46')"),('d[i]>=7-n','d[i]>=5-n'),
    ('if(t+m<4+z)','if(t+m<2+z)'),('7*z-2*t+m+n-7','7*z-2*t+m+n-11'),('n==5','n==3'),
    ('v[7]==7','v[7]==11'),('if(v[i]<7','if(v[i]<11'),('card(w,7)','card(w,11)')]:
    s=replace(s,a,b)
s=replace(s,'if(t+m<2+z)continue;', 'if(t+m<2+z||d[S[0]]+d[S[1]]+d[S[2]]+t+n<11)continue;')
exec(s)
s='def audit(t,q)'+(D.parent/'vertical/audit.py').read_text().split('def audit(t,q)')[1]
s=replace(s,"['34','35','36','24','25','26']","['33','34','35','36']")
s=replace(s,"{4:128,5:16,6:1}","{3:500,4:128,5:2,6:0}")
exec(replace(s,'48-b','46-b'))
