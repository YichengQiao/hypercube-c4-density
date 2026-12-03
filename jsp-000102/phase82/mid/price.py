from pathlib import Path
import subprocess as sp,time,gzip,json,os,sys
from collections import Counter
P=Path(__file__).resolve().parent
R=P.parent/'radius'
def build(t):
    src=(R/'worker.cpp').read_text().replace('assert(n==19)','assert(n==17)')
    src=src[:src.index("   V accum(")]+(P/'pext.inc').read_text()+src[src.index("   B.push_back("):]
    src=src.replace("struct Factor{V var,val;};","#include <immintrin.h>\nusing Short=vector<short>;struct Factor{V var;Short val;};")
    src=src.replace("V var, penalty;","V var; Short penalty;").replace("?-500:","?-56:")
    plan=(R/'plan.hpp').read_text().replace('extended[x]=a;',"""
            if(design>=100){
                unsigned h=(x*0x9e37b979U) ^ design;
                h = (h^(h>>16))*0xd2104ab5U;
                h = (h^(h>>15))*0x1530cd19U;
                if((h>>24) < unsigned(35+10*(design%10))) a.reset();
            } else if(design>=10){
                const int variant=design-10;
                for(int q=0;q<8 && a.count()>size_t(4+variant/8);++q)
                    a.reset(x^(1<<((q+variant)%8)));
            }
            extended[x]=a;""").replace("style<=(design?4:0)","style<=(design==1?4:0)")
    plan=plan.replace('if(fill<bestfill',"""if(design==2)fill+=500*d;
                if(design==3)fill+=2*d;
                if(design==4)fill=10000*fill/(d+1);
                if(design==5)fill+=10*d;
                if(design==6)fill=100*fill+((i*0x9e37bd79u)%100);
                if(fill<bestfill""")
    src=src.replace("width<=22","width<=24")
    (t/'plan.hpp').write_text(plan)
    (t/'price.cpp').write_text(src)
    sp.run(['g++','-I',R,'-O3','-std=c++20','-march=native',t/'price.cpp','-o',t/'price'],check=True)
def price(t,rows,cfg):
    cap,width,style,mode=cfg
    src=''.join('17 '+' '.join(map(str,w))+' 0\n' for _,w in rows)
    assert all(len(w)==17 for _,w in rows)
    out=sp.check_output([t/'price',str(cap),str(width),str(style)],env={**os.environ,'TWEAK':str(mode)},input=src.encode(),timeout=160)
    results=[list(map(int,s.split())) if s!=b'x' else [0] for s in out.splitlines()]
    assert len(results)==len(rows)
    return results
if __name__=='__main__':
    t=Path('/tmp/mid82')
    build(t)
    ws=json.loads(gzip.decompress((P/'mid.gz').read_bytes()))['words']
    rows=ws[::89]
    for style,width in ((0,18),(0,19),(0,20)):
        cfg=(280000,width,style,-1)
        t0=time.monotonic();rs=price(t,rows,cfg)
        print(cfg,Counter((v,'x' if len(r)==1 else r[-1])for r,(v,_) in zip(rs,rows)),time.monotonic()-t0,flush=True)
