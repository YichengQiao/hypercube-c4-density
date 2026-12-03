"""Compare alternating reachability against brute-force independent sets and deletion ranks."""
from children import *
TEST=r"""
int main(){
 unsigned long tested=0;
 for(U w=0;w<65536;w++){
   A g{};for(int i=0;i<4;i++)g[i]=(w>>(4*i))&15;
   int best=0;U meet=0;
   // For a fixed left set, all non-neighbours on the right must
   // be selected in a maximum independent set.
   for(int m=0;m<16;m++){
     U ban=0;for(int i=0;i<4;i++)if(m>>i&1)ban|=g[i];
     U q=m|((15^ban)<<4);
     if(popcount(q)>best){best=popcount(q);meet=q;}
     if(popcount(q)==best)meet&=q;
   }
   Match sol(g);assert(sol.n==8-best);
   W need=sol.core(g);assert(meet==((need&15)|((need>>28)&240)));
   U keep=sol.essential(g);
   for(int i=0;i<4;i++)for(U j=g[i];j;j&=j-1){
       int h=countr_zero(j);A sub=g;sub[i]^=1u<<h;
       int b=0;
       for(int m=0;m<16;m++){
         U ban=0;for(int k=0;k<4;k++)if(m>>k&1)ban|=sub[k];
         b=max(b,popcount(U(m))+4-popcount(ban));
       }
       bool expected=(keep>>i&1)&&sol.to[i]==h;
       assert((b>best)==expected);tested++;
   }
 }
 cout<<tested<<endl;
}
"""
def run(rec):
    t=cpu()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'a';compile(makecode().split('int main(')[0]+TEST,exe)
        count=int(subprocess.check_output([exe]))
    assert count==524288
    checked=dict(graphs=65536,deletions=count)
    out=dict(checked=checked,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=D/'audit.json'
    if rec:lock.write_text(json.dumps(out,indent=1)+'\n')
    assert read(lock)['checked']==checked
    print(out)
if __name__=='__main__':run('--record'in sys.argv)
