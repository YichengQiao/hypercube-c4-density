"""Independent physical check of all emitted words and block accounting."""
from sweep import *
def alt():
    p=(H/'single11/alternate.cpp').read_text()
    p=p.replace('==11','==13').replace('<11','<13')
    p=g.replace(p,'if(deg[i]+deg[128+i]>7)','if(deg[i]+deg[128+i]>7||(deg[i]==4&&deg[128+i]>=3))')
    return p
s=(H/'single11/check.py').read_text()
s=s.replace("(D/'alternate.cpp').read_text()","alt()").replace("list(range(46-6*n,{5:30,6:28,7:22}[n]+1,2))","axis(n)").replace('or [5,6,7]','or list(range(2,8))')
s=g.replace(s,"data.extend(lines[:32])","data.extend(lines)").replace("data.append(lines[j-i])","pass")
exec(s)
