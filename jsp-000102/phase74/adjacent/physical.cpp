using Edge=pair<int,int>;
using Edit=tuple<int,int,int,int,int>;
struct Physical{
 int idx[128][128];
 vector<Edge> edge;
 vector<array<int,4>>faces;
 Physical(){
   for(int i=0;i<128;i++)for(int j=0;j<i;j++)if(wt(i^j)==1){
      idx[i][j]=idx[j][i]=edge.size();edge.push_back({j,i});
   }
   for(int i=0;i<128;i++)for(int j=i+1;j<128;j++)if(wt(i^j)==2 &&(i&j)==i){
      int d=(i^j)&-(i^j),a=i^d,b=j^d;
      faces.push_back({idx[i][a],idx[a][j],idx[i][b],idx[b][j]});
   }
   assert(edge.size()==448&&faces.size()==672);
 }
 set<Edit> census(Layer g){
  bool taken[448];
  for(int k=0;k<448;k++){
     auto [x,y]=edge[k];taken[k]=g[x]&(x^y);
  }
  set<Edit>res;
  for(int x=0;x<128;x++)for(int y=x;y<128;y++)if(wt(x^y)<=2){
    int flag[448]={},old=0;
    vector<Edge> labels;
    int left=0,right=0;
    for(int i=0;i<448;i++){
       auto [a,b]=edge[i];bool l=a==x||b==x,r=a==y||b==y;
       if(l||r){
         flag[i]=1<<labels.size();labels.push_back({a,b});
         if(l)left|=flag[i];if(r)right|=flag[i];if(taken[i])old|=flag[i];
       }
    }
    int n=1<<labels.size();vector<uint8_t>ban(n);
    for(auto f:faces){
       bool open=false;int op=0;
       for(int i:f){
          if(!flag[i]&&!taken[i])open=true;
          op|=flag[i];
       }
       if(!open){assert(op);ban[op]=1;}
    }
    for(int k=1;k<n;k*=2)for(int s=0;s<n;s+=2*k)
       for(int h=0;h<k;h++)ban[s+k+h]|=ban[s+h];
    assert(!ban[old]);
    int score=wt(old);
    vector<int>top,other;
    for(int i=0;i<n;i++)if(!ban[i]&&wt(i)>=score)score=wt(i);
    for(int i=0;i<n;i++)if(!ban[i]){
      if(wt(i)==score)top.push_back(i);
      if(x!=y&&wt(i)==score-1)other.push_back(i);
    }
    auto used=[&](int bits,int t){
       int z=0;
       for(;bits;bits&=bits-1){
           auto [a,b]=labels[low(bits)];
           if(a==t||b==t)z|=a^b;
       }
       return z;
    };
    auto covered=[&](int bits){
       assert(bits);auto [a,b]=labels[low(bits)];
       return wt(used(bits,a))==wt(bits)||wt(used(bits,b))==wt(bits);
    };
    auto add=[&](int a){
      if(a==old)return;
      if(x!=y&&(!((a^old)&~left)||!((a^old)&~right)))return;
      res.insert({x,x==y?-1:y,used(a,x),x==y?0:used(a,y),wt(a)-wt(old)});
    };
    for(int a:top)add(a);
    for(int a:other){
        bool ok=true;
        for(int b:top)if(covered(b&~a)){ok=false;break;}
        if(ok)add(a);
    }
  }
  return res;
 }
 vector<pair<Layer,int>> combine(Layer g,set<Edit> a){
   vector<pair<Layer,int>>out;
   vector<Edit>single,base{{-1,-1,0,0,0}};
   for(auto v:a)(get<1>(v)<0?single:base).push_back(v);
   assert(single.size()<16);
   for(auto b:base)for(int v=0;v<(1<<single.size());v++){
       vector<pair<int,int>>choice;
       if(get<0>(b)>=0)choice={{get<0>(b),get<2>(b)},{get<1>(b),get<3>(b)}};
       bool ok=true;
       for(int i=0;i<int(single.size());i++)if(v>>i&1){
          int x=get<0>(single[i]);
          for(auto [j,k]:choice)if(wt(j^x)<=2)ok=false;
          choice.push_back({x,get<2>(single[i])});
       }
       if(!ok)continue;
       Layer a=g;
       for(auto [x,z]:choice){
           a[x]=z;
           for(int d=1;d<128;d*=2)a[x^d]=(a[x^d]&~d)|(z&d);
       }
       for(auto f:faces){
          int hits=0;
          for(int j:f){auto [x,y]=edge[j];hits+=!!(a[x]&(x^y));}
          assert(hits<=3);
       }
       out.emplace_back(a,choice.size());
   }
   return out;
 }
};
