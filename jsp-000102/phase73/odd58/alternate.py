from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'near246'))
from compare import code,digest,cpu,subprocess,gzip,json,hashlib,argparse,J,resource
def source():
    head='for(auto a:v[i])for(auto b:v[i+1]){'
    flag='if(a.n+b.n>43)continue;'
    assert head in code(1) and flag in code(1)
    src=code(1).replace(head,"""
      int side=i;
      if(v[i+1].size()>v[i].size()){swap(v[i],v[i+1]);side++;}
      std::sort(v[i+1].begin(),v[i+1].end(),[](Opt x,Opt y){return x.n<y.n;});
      for(auto a:v[i])for(auto b:v[i+1]){""").replace(flag,"if(a.n+b.n>43)break;")
    src=src.replace('int n=0;for(U v=l;', """
    int n=0;
    for(U v=l;v;v&=v-1){
      int i=countr_zero(v);U choices=r&adj[i];
      if(choices){
         int k=countr_zero(choices);
         mate[k]=i; ++n;
         l-=1u<<i; r-=1u<<k;
      }
    }
    for(U v=l;""")
    assert ')r[2]++;' in src
    src=src.replace(')r[2]++;',"""){
          // Preserve graph and cardinality, change the exposed vertices by
          // translating the two endpoint arrays before re-matching.
          auto open=[](G x,G y,int q){
             G d={};
             for(int k=0;k<6;k++)for(U v=x[k]&y[k];v;v&=v-1)d[k]|=1u<<(q^countr_zero(v));
             W u=compute(d,d).free,z=0;
             for(;u;u&=u-1)z|=1ull<<(q^countr_zero(u));
             return z;
          };
          W U0[32],U1[32];bool found=false;
          for(int q=0;q<32;q++){
             U0[q]=open(f,t[side].q,q);
             U1[q]=open(g,t[side^1].q,q);
          }
          for(int p=0;p<32&&!found;p++)for(int q=0;q<32&&!found;q++){
             W w=U0[p]&U1[q]&H[k];
             found=a.n+b.n+popcount(w)+compute(f,g,~w).count>19+popcount(H[k]);
          }
          if(!found)r[2]++;
        }""")
    return src
def build(p,inc,gpu):
    cmd=['g++','-std=c++20','-O3','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',p/'other']
    if gpu:cmd+=['-DGPU','-I'+inc,'-L/usr/lib/wsl/lib','-lcuda']
    subprocess.run(cmd,input=source().encode(),check=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('work',type=Path);ap.add_argument('--cpu',action='store_true')
    ap.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    o=ap.parse_args();build(o.work,o.include,not o.cpu)
