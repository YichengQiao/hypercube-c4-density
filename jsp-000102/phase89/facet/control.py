"""Exhaust both matching and mandatory-vertex outputs on all induced Q3 graphs."""
from pathlib import Path
import tempfile, subprocess
p=Path(__file__).resolve().parent
s=(p/'column.inc').read_text().split('struct High{')[0]
s='#include <bits/stdc++.h>\nusing namespace std;using U=uint32_t;using Graph=array<U,16>;\n'+s
s+=r"""
}
using namespace columns;
int main(){
    for(int x=0;x<64;x++)if(popcount(U(x))%2==0)parity|=bit(x);
    for(U mask=0;mask<4096;mask++){
        Q g{};
        for(int i=0;i<3;i++)for(int x=0;x<4;x++)if(mask>>(4*i+x)&1)
            add(g,site(x,i),site(x,i,1));
        array<Cap,256> ref{};
        for(U avail=1;avail<256;avail++){
            int i=countr_zero(avail);
            U u=avail^bit(i);
            auto a=ref[u],b=ref[u&~g[i]];
            b.n++;b.force|=bit(i);
            ref[avail]=a.n==b.n?Cap{a.n,a.force&b.force}:a.n>b.n?a:b;
        }
        for(U v=0;v<256;v++){
            auto x=eval(g,~W(v),0,true);
            assert(x.n==ref[v].n&&x.force==ref[v].force);
        }
    }
    cout<<"1048576 exact capacities and mandatory sets"<<endl;
}
"""
with tempfile.TemporaryDirectory()as tmp:
    f=str(Path(tmp)/'check')
    subprocess.run(['g++','-std=c++20','-O3','-x','c++','-','-o',f],input=s.encode(),check=True)
    subprocess.run([f],check=True)
