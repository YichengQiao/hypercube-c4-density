"""CPU exhaustive/seeded checks of the very same GPU matching predicate."""
from inputs import *
import subprocess,tempfile,resource
def run(record):
    s=(J/'phase72/bulk/alternative.cpp').read_text()
    func=s[:s.index('struct Data{')]+s[s.index('struct Result{'):s.index('#ifdef GPU')]
    kern=(D/'kernel.cu').read_text().split('extern "C"')[0]
    src=func+'\n#define __device__\n#define __popc std::popcount\n'+kern+r"""
int main(){
 unsigned x=4121078;
 auto next=[&](){x^=x<<13;x^=x>>17;x^=x<<5;return x;};
 W hit=0,improve=0;
 for(int z=0;z<204096;z++){
   G v{};
   if(z<4096){v[0]=unsigned(z&15);v[1]=unsigned(z>>4&15);v[2]=unsigned(z>>8&15);}
   else for(U &t:v){
       t=next();if(z%3==0)t&=next();if(z%3==1)t|=next();
   }
   auto g=v.data();int m=compute(v,v).count;
   for(int k=m;k>=max(0,m-3);k--){
     bool old=easy<0,3,5,1,4,2>(g,k)||easy<2,4,1,5,3,0>(g,k)
       ||easy<5,2,4,0,3,1>(g,k)||easy<1,3,0,4,2,5>(g,k)
       ||easy<3,1,2,0,5,4>(g,k)||easy<4,5,0,2,1,3>(g,k);
     bool more=paths<3,1,2,0,5,4>(g,k)||paths<4,5,0,2,1,3>(g,k);
     assert(k<m||!(old||more));
     hit+=old||more;improve+=more&&!old;
   }
 }
 cout<<hit<<" "<<improve<<"\n";
}
"""
    t=time.monotonic()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'test'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=src.encode(),check=True)
        n,a=map(int,subprocess.check_output([exe]).split())
    assert a>0
    ck=dict(kernel_sha=digest(D/'kernel.cu'),exhaustive=4096,seeded=200000,seed=4121078,
            total_rejections=n,augmentation_only=a,false_rejections=0)
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    out=dict(checked=ck,wall_s=time.monotonic()-t,cpu_s=r.ru_utime+r.ru_stime+time.process_time(),peak_kib=r.ru_maxrss)
    p=D/'sanity.json'
    if record:p.write_text(json.dumps(out,indent=2)+'\n')
    assert load(p)['checked']==ck
    print(out)
if __name__=='__main__':run('--record'in sys.argv)
