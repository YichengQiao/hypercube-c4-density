"""Compact complement-invariant messages and AVX2 gather."""
from geo import *
def build(t):
    s=(t/'gap.cpp').read_text()
    s=edit(s,"Short accum(1<<vars.size());\n   int half=accum.size()/2;",
             "int half=1<<(vars.size()-1); Short accum(half);")
    s=edit(s,"for(int i=0;i<half;i++)accum[i]+=f.val[_pext_u32(i,mask)];",
             (D.parent/'high17/packed.inc').read_text())
    s=edit(s,"reverse_copy(accum.begin(),accum.begin()+half,accum.begin()+half);","")
    s=edit(s,"for(int i=0;i<2*half;i+=2*delta)", """if(half==delta){
          for(int i=0;i<half;i++)result.val[i]=max(accum[i],accum[half-1-i]);
          for(int i=0;i<half;i++)accum[i]=result.val[i]-accum[i];
       }else for(int i=0;i<half;i+=2*delta)""")
    s=edit(s,"auto penalty=move(accum);",
             "if(half!=delta)reverse_copy(result.val.begin(),result.val.begin()+half/2,result.val.begin()+half/2);auto penalty=move(accum);")
    s=edit(s,"int cost=bucket.penalty[address|(val<<xbit)];",
             """int a=address|(val<<xbit);
              int cost=bucket.penalty[min(a,(1<<bucket.var.size())-1-a)];""")
    cc(t,'pack',s)
if __name__=='__main__':build(Path(sys.argv[1]))
