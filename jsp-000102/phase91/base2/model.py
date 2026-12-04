"""Cache small pair minimum prices across rows. Incomplete minima are never charged."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'restore'))
import try2
def source():
 s=try2.source().decode()
 def replace(a,b):
    nonlocal s
    assert s.count(a)==1,a
    s=s.replace(a,b)
 # Each entry uses a fixed, sorted gap-zero vector.
 replace('int changes=0', 'unordered_map<uint64_t,uint8_t> pres; int changes=0')
 replace('for(auto &v:bank[k][t.n[k]]){', '''assert(0<=lo&&lo<=32);
             uint64_t key=(&u-bank[o][t.n[o]].data());
             key=((key*256+t.n[o])*256+t.n[k])*8+o*2+(k==(o^1));
             key=key*33+lo;
             auto cache=pres.find(key);
             if(cache!=pres.end()) {
                 price=cache->second/2;exposed=cache->second%2;
             }else {
             for(auto &v:bank[k][t.n[k]]){''')
 replace('total+=price;', '''if(tried<=220000) {
                 if (pres.size()>1500000) pres.clear();
                 pres.emplace(key,2*price+int(exposed));
             }
             }
             total+=price;''')
 s=s.replace('220000','2000000')
 # Hold a bounded cache of identical bank spans and unchanging pair requirements.
 a=s.index('struct Hit{');b=s.index('auto getforce',a)
 cache=s[a:b]
 replace(cache,'')
 replace(' for(auto t:r){',cache+' for(auto t:r){')
 return s.encode()
