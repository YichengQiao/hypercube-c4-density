from model import *
import model
def source():
 s=model.source().decode()
 s=s.replace('struct Hit{',(P/'vector.inc').read_text()+'\nstruct Hit{')
 a=s.index('       for(auto x=p;x!=e;++x){',s.index('keep=make_shared'))
 b=s.index('       cost+=',a)
 s=s[:a]+"""       const Pl* x0=p;
       if(e-p>=32){
          auto bs=blocks(p,e);
          for(auto&blk:*bs){
             if((count+=16)>limit)return true;
             for(U mask=accepted(blk,u,lo);mask;mask&=mask-1){
                auto x=x0+countr_zero(mask);
                int b=paircap(u,x,cut,lo);
                if(b>=lo)keep->push_back({x,b});
             }
             x0+=16;
          }
       }
"""+s[a:b].replace('x=p','x=x0')+s[b:]
 return s.encode()
if __name__=='__main__':
 import importlib.util
 from run2 import cpu
 t=cpu()
 spec=importlib.util.spec_from_file_location('trial',P/'sweep2.py')
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 i=int(sys.argv[1]);a=int(sys.argv[2])
 with m.tempfile.TemporaryDirectory()as td:
    d=Path(td);q,o=m.plans(d);p=q[o[i]]
    m.old.compile(d,source())
    h,r=m.engine.prepare_input(p,[i])
    x=m.json.load(m.gzip.open(P/f't{i}{a}-0000.json.gz'))
    z=m.old.measure(d,h,r,x['ids'],x['checked']['limit'],60,i)
    assert z['checked']['rc']==0
    assert z['checked']['rows']==x['checked']['rows']
    print('original',x['setup_search_cpu'],'CPU',cpu()-t)
