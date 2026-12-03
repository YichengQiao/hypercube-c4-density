from prices import *
def direct(t):
    q=t/'fv9'
    s=(q/'w.cpp').read_text()
    a=s.index('   // Each factor')
    b=s.index('rest.push_back(move(result));',a)
    s=s[:a]+'''   joined.erase(x);Factor result;result.var.assign(joined.begin(),joined.end());
   result.val.resize(half);
   int delta=1<<b;
   if(delta==half){
       for(int j=0;j<half;j++)
           result.val[j]=max(accum[j],accum[half-1-j]);
   }else{
       for(int j=0;j<half;j+=2*delta)for(int z=0;z<delta;z++)
           result.val[j/2+z]=max(accum[j+z],accum[j+z+delta]);
       reverse_copy(result.val.begin(),result.val.begin()+half/2,result.val.begin()+half/2);
   }
   '''+s[b:]
    s=s[:s.index('  if(answer<1)')]+'  cout<<answer<<" "<<width<<" 0 0 0 0 0 "<<(answer<1)<<"\\n";\n}}\n'
    s=s.replace("Short accum(1<<vars.size());", "Short accum(1<<(vars.size()-1));").replace("int half=accum.size()/2;","int half=accum.size();")
    q=t/'direct';q.mkdir(exist_ok=True)
    (q/'speed.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',t,q/'speed.cpp','-o',q/'price'],check=True)
if __name__=='__main__':
    t=Path('/tmp/high85')
    direct(t)
    rows=json.load(gzip.open(t/'nine.gz'))['words'][::279]
    for width in (19,20,22):
        cfg=[1,width,0,0]
        s=cpu()
        ans=runprice(t/'direct',rows,cfg)
        print(cfg,Counter('x' if len(r)==1 else 'direct' if r[0]<=0 else 'open'for r in ans),cpu()-s,flush=True)
