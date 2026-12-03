"""Sample the full root space and weight by inverse orbit multiplicity."""
from survey import *
RATE=[1,1,128,512,2048,4096]
def build(w):
    src=(w/'scan.cpp').read_text()
    code="""
    std::mt19937_64 draw(987654+A_RATE);
    long sampled=0;double weightSum=0,weightSq=0;
    auto stab=[](W h, const E& q)->int{
      int t=0;E key;
      for(int i=0;i<6;i++){
          int a=std::popcount(h & Q::sub[i][1]);
          if(a>6)t|=1<<i;
          key[i]=q[i]*16+std::min(a,13-a);
      }
      E pos;int n=0;
      auto find=[&](auto& self,int j,int used)->void{
        if(j<6){
          for(int i=0;i<6;i++)if(!(used>>i&1)&&key[j]==key[i]){
             pos[j]=i;self(self,j+1,used+(1<<i));}
          return;
        }
        for(W r=h;r;r&=r-1){
           int x=std::countr_zero(r)^t,y=t;
           for(int i=0;i<6;i++)y^=(x>>pos[i]&1)<<i;
           if(!(h>>y&1))return;
        }
        n++;
      };find(find,0,0);return n;
    };
    """
    src=src.replace('int goal=','int A_RATE=atoi(argv[2]);'+code+'int goal=')
    src=src.replace('placements++;if(counts)continue;','placements++;if(draw()&(A_RATE-1))continue;sampled++; double vSum=0;')
    src=src.replace('++pass;',"""++pass;
                  int ties=0;
                  for(int j=0;j<6;j++)if(p.d[j]==p.d[5]){
                    int z=std::popcount(H&Q::sub[j][0]);if(std::min(z,13-z)==k)ties++;
                  }
                  vSum+=double(stab(H,p.d))*group.size()/(3840*ties);continue;
    """)
    src=src.replace('prune:;','prune:weightSum+=vSum;weightSq+=vSum*vSum;')
    src=src.replace('total+=placements;','total+=placements;printf("%ld %.5f %.5f\\n",sampled,weightSum*A_RATE,sqrt(weightSq*A_RATE*(A_RATE-1)));')
    f=w/'draw.cpp';f.write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',f,'-o',w/'draw'],check=True)
def main(o):
    t=cpu();res=[]
    with tempfile.TemporaryDirectory()as tmp:
        w=o.work or Path(tmp)
        if not (w/'ob').exists():w.mkdir(exist_ok=True);prepare(w)
        build(w)
        for z in range(36,42):
            t0=cpu()
            x=subprocess.run([w/'draw','247',str(RATE[z-36])],input=(w/f'input{z}').read_bytes(),check=True,capture_output=True,timeout=24)
            s=x.stdout.decode().splitlines()[-1].split()
            if RATE[z-36]==1:assert round(float(s[1]))==len(read(D/f'{z}.json.gz')['checked']['rows'])
            row=dict(z=z,rate=RATE[z-36],samples=int(s[0]),estimate=round(float(s[1]),2),SE=round(float(s[2]),2),
                     raw=x.stderr.decode().splitlines(),cpu_s=round(cpu()-t0,3))
            print(row,flush=True);res.append(row)
    f=D/'estimate.json'
    data=dict(rows=res,cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:f.write_text(json.dumps(data,indent=2)+'\n')
    for u,v in zip(data['rows'],json.loads(f.read_bytes())['rows'],strict=True):
        assert all(u[k]==v[k]for k in u if k!='cpu_s')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path);p.add_argument('--record',action='store_true')
    main(p.parse_args())
