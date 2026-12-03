"""Split masks into two parts. A parity bound skips only impossible roles."""
from pathlib import Path
import subprocess as sp
import sys
P=Path(__file__).resolve().parent
def build(t):
    s=(t/'quickmark.cpp').read_text()
    s=s.replace('for(int c:at)if(c)stars0.push_back(c);','')
    s=s[:s.index('int touched[32768]')]+s[s.index('uint64_t valid'):];s=s.replace(';    uint64_t valid',';\n    uint64_t valid')
    s=s[:s.index('for(int m=(-deletable)')]+r'''
    for(int c:at)if((c&deletable)&&(multi||pc(c)>=2)) stars0.push_back(c);
    struct Half{int touched,par,sing,net;};
    Half lo[128],hi[256];
    auto prep=[&](Half *a,int mask,int off){
        a[0]={0,0,0,0};
        for(int m=-mask&mask;m;m=(m-mask)&mask){
            int b=ray[countr_zero(unsigned(m))+off];
            auto u=a[m&(m-1)];
            a[m]={u.touched|b,u.par^b,(u.sing&~b)|(b&~u.touched),pc((u.par^b)&~odd)-3*pc(m)};
        }
    };
    int lm=deletable&127,hm=deletable>>7;
    prep(lo,lm,0);prep(hi,hm,7);
    auto touch=[&](int m){return lo[m&127].touched|hi[m>>7].touched;};
    using Mask=__uint128_t;
    Mask allow[9]={},up[56]={}; // possible net scores from -21 to 24
    for(int m=lm;;m=(m-1)&lm){
        int d=pc(m);
        Mask bit=Mask(1)<<m;
        for(int i=max(0,5-d); i<=7-d;i++)allow[i]|=bit;
        up[lo[m].net+24]|=bit;
        if(!m)break;
    }
    for(int i=54;i>=0;i--)up[i]|=up[i+1];
    // Every odd-size multiple square is counted once in the upper
    // bound; on the even-size ones the two odd-parity sets are XORed.
    for(int h=0;h<=hm;h++)if(!(h&~hm)){
      auto h0=hi[h];
      int thresh=1-pc(odd)-h0.net;
      auto avail=allow[pc(h)]&up[max(0,thresh+24)];
      while(avail){
       int l=uint64_t(avail)?countr_zero(uint64_t(avail)):64+countr_zero(uint64_t(avail>>64));
       avail &= avail-1;
       int m=h*128+l;
       auto a0=lo[l];
       int r=pc(m);
       int touched0=a0.touched|h0.touched,par0=a0.par^h0.par^odd;
       int sing0=(a0.sing&~h0.touched)|(h0.sing&~a0.touched);
''' + s[s.index('if(pc(touched[m]&par[m])<1+3*r)'):]
    for key in ['touched','sing','par']:s=s.replace(key+'[m]',key+'0')
    s=s.replace('touched[mstar]','touch(mstar)').replace('touched[m^mstar]','touch(m^mstar)')
    # Close both loops over high and low submasks.
    s=s.replace('kept.push_back({m,candidate,sing0,solo});','kept.push_back({m,candidate,sing0,solo});}')
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,'-x','c++','-','-o',t/'fast'],input=s.encode(),check=True)
if __name__=='__main__':
    build(Path(sys.argv[1]))
