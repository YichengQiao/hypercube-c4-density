from project import *
def source():
    s=(D/'high.cpp').read_text()
    return s[:s.index('  for(auto q:')]+'''
  int ix=distance(far.begin(),find(far.begin(),far.end(),Row{a,b,c,d,h,H,u,v}));
  array<vector<Block>,57> classes;
  for(auto z:extend(a)){assert(n(get<1>(z))>=52&&n(get<1>(z))<=56);classes[n(get<1>(z))].push_back(z);}
  for(auto &[t,y,q]:extend(b))if(n(y)<=53)for(auto &[s,x,p]:classes[105-n(y)]){
    hist[{s+t,0,0}]++;
    S sp=sum;
    auto B=spec(x)+spec(y);
    bool ok=true;
    for(int i=0;i<5;i++)if(sum[i]-B[i]<19||sum[i]-B[i]>21)ok=false;
    if(!ok)continue;
    hist[{s+t,0,1}]++;
    if(greedy(multi(six(x,x,0),six(y,y,0)))>14||matching(x,y,~0u)>7)continue;
    hist[{s+t,0,2}]++;
    for(M w:sets(x,y,25)){
      auto W=sets(a,b,12,~((p&q&w)|(H&~h)));
      if(W.empty())continue;
      hist[{s+t,0,3}]++;
      cout<<"B "<<ix<<" "<<s+t<<" "<<p<<" "<<q<<" "<<w;
      for(auto &g:{x,y})for(auto m:g)cout<<" "<<m;
      cout<<endl;
    }
  }
 }
 cerr<<nf<<endl;
 for(auto &[r,k]:hist){auto [a,b,c]=r; cout<<a<<" "<<b<<" "<<c<<" "<<k<<endl;}
}
'''
if __name__=='__main__':print(source())
