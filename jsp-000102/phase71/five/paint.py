from wide40 import *
def make():
    s=source().split('int target=')[0].replace('correlate.hpp','correlatelast.hpp').replace('int main(','#include "orient.hpp"\nint main(')
    s+='loadNear(argv[1]);'+(D/'last.hpp').read_text()
    i=s.index('    cout<<"D "');end=s.index('\n',i)
    return s[:i]+'paint(c,m,s,F);'+s[end:]+'for(auto z:ext)cerr<<z<<" ";cerr<<endl; }'
if __name__=='__main__':print(make())
