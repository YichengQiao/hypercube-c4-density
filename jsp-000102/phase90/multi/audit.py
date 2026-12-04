from solve import *
s=(V/'independent.py').read_text().split('def test')[0]
for a,b in [("'h+need!=50')","'h+need!=44')"),('d[i]>=7-n','d[i]>=4-n'),
    ('if(t+m<4+z)','if(t+m<1+z)'),('7*z-2*t+m+n-7','7*z-2*t+m+n-13'),('n==5','n<=3'),
    ('v[7]==7','v[7]==13'),('if(v[i]<7','if(v[i]<13'),('card(w,7)','card(w,13)')]:
    s=replace(s,a,b)
s=replace(s,'if(t+m<1+z)continue;', 'int u=n+t-1-3*z;for(int a:S)u+=d[a];if(u<0)continue;')
s=replace(s,"    cc(t,'reverse',s)","    cc(t,'reverse',rev(s))")
def rev(s):
    s=replace(s,'if(rb+n<J)continue;', 'if(rb+n<J||rb+n-J>1)continue;')
    return replace(s,'assert(v[7]==13);',"""assert(v[7]==13);
         int g[8][2]={};
         for(int e:w)for(int f:faces[e])if(!tmp[f]){
             int i=countr_zero(unsigned(diag[f])^(1U<<(e&7)));
             ++g[i][e>>(i+3)&1];
         }
         for(int i=0;i<8;i++)if(v[i]==13){
             int q=15-split[i][0]-split[i][1];
             if(q<z||(q==z&&min(split[i][0],split[i][1])<n))return;
             if(min(g[i][0],g[i][1])<2)return;
         }""")
exec(s)
s='def audit(t,q)'+(J/'phase89/vertical/audit.py').read_text().split('def audit(t,q)')[1]
s=replace(s,"['34','35','36','24','25','26']","labels")
s=replace(s,"{4:128,5:16,6:1}","{2:200,3:100,4:3,5:1,6:1}")
s=replace(s,"if q=='17':", """cc(t,'plain',replace((t/'v.cpp').read_text(),'++live;if(!quick)inspect(w);',
        "++live;if(extra<=1){vector<int> t(w,w+15);sort(t.begin(),t.end());for(int e:t)cout<<e<<' ';cout<<endl;}"))
    if q=='17':""")
s=replace(s,"assert ok==expected or (z==1 and n==6 and ok<=expected),(k,ok,expected)","""plain=sp.run([t/'plain',*args],input=buf,check=True,capture_output=True)
                assert set(plain.stdout.splitlines())==set(p.splitlines()),(k,ok,expected)""")
exec(replace(s,'48-b','44-b'))
