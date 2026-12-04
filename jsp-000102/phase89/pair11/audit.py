from solve import *
s=(V/'independent.py').read_text().split('def test')[0]
for a,b in [("'h+need!=50')","'h+need!=46')"),('d[i]>=7-n','d[i]>=5-n'),
    ('if(t+m<4+z)','if(t+m<2+z)'),('7*z-2*t+m+n-7','7*z-2*t+m+n-11'),('n==5','n==3'),
    ('v[7]==7','v[7]==11'),('if(v[i]<7','if(v[i]<11'),('card(w,7)','card(w,11)')]:
    s=replace(s,a,b)
s=replace(s,'if(t+m<2+z)continue;', 'if(t+m<2+z||d[S[0]]+d[S[1]]+t+n<8)continue;')
s=replace(s,"    cc(t,'reverse',s)","    cc(t,'reverse',s.replace('if(rb+n<J)continue;', 'if(rb+n<J||rb+n-J>=3)continue;'))")
exec(s)
s='def audit(t,q)'+(D.parent/'vertical/audit.py').read_text().split('def audit(t,q)')[1]
s=replace(s,"['34','35','36','24','25','26']","['23','24','25','26']")
s=replace(s,"{4:128,5:16,6:1}","{3:500,4:128,5:2,6:1}")
s=replace(s,'if q==\'17\':',"""cc(t,'plain',replace((t/'v.cpp').read_text(),'++live;if(!quick)inspect(w);',
        "++live;if(extra<=2){vector<int> t(w,w+15);sort(t.begin(),t.end());for(int e:t)cout<<e<<' ';cout<<endl;}"))
    if q=='17':""")
s=replace(s,"assert ok==expected or (z==1 and n==6 and ok<=expected),(k,ok,expected)","""plain=sp.run([t/'plain',*args],input=buf,check=True,capture_output=True)
                assert ok<=expected and set(plain.stdout.splitlines())==set(p.splitlines()),(k,ok,expected)""")
exec(replace(s,'48-b','46-b'))
