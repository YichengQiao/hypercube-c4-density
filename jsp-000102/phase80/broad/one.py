from big import *
from collections import defaultdict
def run(d):
 c=(root/'phase79/lights/local.cpp').read_text().split('int main(')[0]
 c=c.replace('struct Case{','struct Case{int X,minX;').replace('const int u=lowq', '''if(x==X){hi=min(hi,3);lo=max(lo,minX);if(lo>hi)return false;}
                const int u=lowq''')
 # bound only for charge, retain actual bounds for propagation
 c=c.replace('row[x]={lo,hi,u,g,h}', 'row[x]={yes,8-no,u,g,h}').replace('for(int d=lo;d<=hi;d++){','for(int d=lo;d<=hi;d++){ if(x==X&&(d>3||d<minX))continue;')
 c+=(here/'one.cpp').read_text()
 (d/'one.cpp').write_text(c);exe=d/'one'
 subprocess.run(['g++','-O3','-march=native','-std=c++20',str(d/'one.cpp'),'-o',str(exe)],check=True)
 v=(d/'14').read_text().splitlines()
 a=defaultdict(list)
 for s in (d/'d14').read_text().splitlines():
  i,t,m=map(int,s.split())
  assert t==0
  a[i].append(m)
 with (d/'rows').open('w')as f:
  for i,ls in a.items():print(i,len(ls),v[i-1],*ls,file=f)
