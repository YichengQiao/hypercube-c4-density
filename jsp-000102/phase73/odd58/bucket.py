from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'near246'))
from compare import code,digest,cpu,subprocess,gzip,json,hashlib,argparse,J,resource
def source():
    start='for(auto &x:out[i])for(auto &y:out[i+1])m[k].check(x,y,job.r[k].H);'
    assert start in code(0)
    return code(0).replace(start,"""
      auto &a=out[i],&b=out[i+1];
      if(b.size()>a.size())swap(a,b);
      long total=m[k].tests+long(a.size())*b.size();
      sort(b.begin(),b.end(),[](auto &x,auto &y){return x.cost<y.cost;});
      for(auto &x:a)for(auto &y:b){
         if(x.cost+y.cost>43)break;
         m[k].check(x,y,job.r[k].H);
      }
      m[k].tests=total;
    """)
def build(p,inc,gpu):
    cmd=['g++','-std=c++20','-O3','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',p/'judge']
    if gpu:cmd+=['-DGPU','-I'+inc,'-L/usr/lib/wsl/lib','-lcuda']
    subprocess.run(cmd,input=source().encode(),check=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('work',type=Path);ap.add_argument('--cpu',action='store_true')
    ap.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    o=ap.parse_args();build(o.work,o.include,not o.cpu)
