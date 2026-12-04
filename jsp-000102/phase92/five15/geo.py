from pathlib import Path
Q=Path(__file__).resolve().parents[2]/'phase87/arms'
s=(Q/'geo.py').read_text()
join=(Q/'join.cpp').read_text().replace('!=52','!=54').replace('==114','==118')
for a,b in [('57','59'),("'114'","'118'"),('0,53,2','0,55,2'),('52-','54-'),("(P/'join.cpp').read_text()","join"),('else 22','else 24')]:
    assert a in s,a
    s=s.replace(a,b)
s=s.replace("s=s[:s.index('       if(delta==0)')]+s[s.index('       if(h<3'):]","""s=s.replace('vector<int>sites;', 'for(int e:w)if(hit[e]==7)return; if(*min_element(dir,dir+8)<5)return; vector<int>sites;')
    s=s.replace('if(delta==0)for','if(delta==0){int dz=0;for(int i=0;i<=h;i++)if(!(mask[i]&128))dz+=(st[sub[i]]&128)?-1:1;if(dz<0)return false;}if(delta==0)for')""")
exec(s)
