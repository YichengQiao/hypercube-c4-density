"""Prefer rectangles whose possible site deletions consume the remaining budget."""
import run
from run import *
original=cached.st
def source():
 s=original().decode()
 s=s.replace('rank=5;U point','rank=5,priority=32;U point')
 a=s.index('            for(int v=1;v<rank;v++)')
 b=s.index('\n         }',a)
 s=s[:a]+'''            U cheap=0;
            for(int a=0;a<n;a++)cheap|=~b[t[a]].force;
            for(int v=1;v<=n;v++)if(m[v]){
                U hot=m[v]&~cheap;
                int pr=v==1?0:v+(hot?0:8);
                if(pr>=priority)continue;
                priority=pr;
                U candidates=hot?hot:m[v];
                rank=v;point=candidates&-candidates;int z=0;
                for(int a=0;a<n;a++)if(bits[a]&point)row[z++]=t[a];
                assert(z==v);
            }''' + s[b:]
 return s.encode()
if __name__=='__main__':
 if not __debug__:raise ValueError()
 sys.modules['focus']=sys.modules[__name__]
 cached.st=source
 with tempfile.TemporaryDirectory()as d:main(Path(d))
