from pathlib import Path
s=(Path(__file__).resolve().parents[2]/'phase85/three/geo.py').read_text()
def extra():
    s=(J/'phase85/three/extend.cpp').read_text().replace('54','56')
    return s.replace("if(j==final){inspect(w);return;}", """if(j>=6&&delta+5*(final-j)<need)return;
         if(j==final){
           for(int i=m+6;i<15;++i){
              bool ok=false;
              for(int f:squares[w[i]])if(f/256%8!=7 && !parity[f])ok=true;
              if(!ok)return;
           }
           inspect(w);return;}""")
for a,b in [('57','59'),('114','118'),('54-a','56-a'),('18,37','20,37'),('20 if n==6 else 24','22 if n==6 else 26'),
  ('s=s[:s.index(\'       if(delta==0)\')]+s[s.index(\'       if(h<3\'):]','pass'),
  ("(D/'extend.cpp').read_text()","extra()"),('if(*min_element','for(int e:w)if(hit[e]==7)return;if(*min_element')]:
    assert a in s,a;s=s.replace(a,b)
exec(s)
