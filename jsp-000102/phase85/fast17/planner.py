"""Cache fill costs until the local bag or an internal link changes."""
from fast import *
def make_plan(t):
    s=(t/'plan.hpp').read_text()
    s=edit(s,"while(alive.any()){","""int cache[256];std::fill(cache,cache+256,-1);
        while(alive.any()){""")
    s=edit(s,"int fill=0;for(size_t u=set._Find_first();u<256;u=set._Find_next(u))fill+=(set&~g[u]).count();",
        """int fill=cache[i]; if(fill<0){
                   fill=0;
                   for(size_t u=set._Find_first();u<256;u=set._Find_next(u))fill+=(set&~g[u]).count();
                   cache[i]=fill;
               }""")
    s=edit(s,"B c=g[win];c.set(win);",
        """B c=g[win],changed=c;
            for(size_t u=c._Find_first();u<256;u=c._Find_next(u))
                if((c&~g[u]).count()>1)changed|=g[u];
            for(size_t u=changed._Find_first();u<256;u=changed._Find_next(u))cache[u]=-1;
            c.set(win);""")
    s=edit(s,"Trial best;","Trial best; bool flag[256]={};for(int x:V)flag[x]=true;")
    s=edit(s,"V.contains(y)","flag[y]")
    s=edit(s,"V.contains(x^(1<<i))","flag[x^(1<<i)]")
    s=edit(s,"if(merit>best.merit){best={width,merit,order,chosen};}","""if(merit>best.merit){best={width,merit,order,chosen};}
        if(getenv("FIRST_FIT"))return best;""")
    (t/'quickplan.hpp').write_text(s)
    src=edit((t/'byte.cpp').read_text(),'#include "plan.hpp"','#include "quickplan.hpp"')
    geo.cc(t,'quick',src)
if __name__=='__main__':make_plan(Path(sys.argv[1]).resolve())
