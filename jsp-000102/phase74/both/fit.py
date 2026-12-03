"""Select smallest greedy covering in each bin; also allow exchange of the two sheets."""
from group import *
def method():
    s=(D/'group.cpp').read_text()
    s=s.replace('vector<Group>pool;\n    for(auto&v:batch){\n       s[1]++;',r"""
    s[1]+=batch.size();
    vector<Group>pool,bestpool;
    vector<pair<int,short>> choices(batch.size());
    vector<int>order(batch.size());iota(order.begin(),order.end(),0);
    vector<tuple<int,W,W,W>>keys(order.size());
    for(int style=0;style<8;style++){
      if(style){
        for(int ix:order){
          auto &v=batch[ix].s;
          W a=0,c=0,j=W(v[0][5])<<32|v[1][5];
          for(int k=0;k<5;k++){
            a=(a*1238937220310989ull) + ((v[0][k]&65535u)<<16) + (v[1][k]&65535u);
            c=(c*1238937220310989ull) + (v[0][k]&~65535u) + (v[1][k]>>16);
          }
          int sm=popcount(j);
          if(style==1)keys[ix]={0,a,c,j};
          if(style==2)keys[ix]={0,c,a,j};
          if(style==3)keys[ix]={0,j,a,c};
          if(style==4)keys[ix]={sm,j,c,a};
          if(style==5)keys[ix]={sm,a,c,j};
          if(style==6)keys[ix]={sm,c,a,j};
          if(style==7)keys[ix]={sm,0,0,W(ix)};
        }
        sort(order.begin(),order.end(),[&](int i,int j){return tie(keys[i],i)<tie(keys[j],j);});
      }
      pool.clear();
      for(int ix:order){
       Bin v=batch[ix];
""")
    s=s.replace('int best=-1,score=-1;', 'int best=-1,score=-1,flip=0;')
    s=s.replace('for(int k=int(pool.size())-1;k>=0;k--){','for(int k=int(pool.size())-1;k>=0;k--)for(int h=0;h<2;h++){')
    for a,b in [('z.s[0][j]&v.s[0]', 'z.s[0][j]&v.s[h]'),('z.s[1][j]&v.s[1]', 'z.s[1][j]&v.s[h^1]'),('t<max(z.x,reqx)', 't<max(z.x,h?reqy:reqx)'),('u<max(z.y,reqy)','u<max(z.y,h?reqx:reqy)'),('best=k;score=t+u;', 'best=k;score=t+u;flip=h;')]:s=s.replace(a,b)
    s=s.replace('if(best<0){best=pool.size()', 'if(flip){swap(v.s[0],v.s[1]);swap(reqx,reqy);v.mv^=32;} if(best<0){best=pool.size()')
    s=s.replace('assert(links[v.id].first<0);links[v.id]={ng+best,v.mv};\n    }',r"""
          choices[ix]={ng+best,v.mv};
      }
      if(!style||pool.size()<bestpool.size()){
           bestpool=pool;
           for(int ix:order)links[batch[ix].id]=choices[ix];
      }
    }
    pool=bestpool;
""")
    s=s.replace('for(auto&v:batch){','for(auto v:batch){if(v.mv!=links[v.id].second)swap(v.s[0],v.s[1]);')
    return s
if __name__=='__main__':
    import inspect
    src=inspect.getsource(main).replace("(D/'group.cpp').read_text()", "method()").replace("f'group{d}.json'","f'fit{d}.json'")
    exec(src);main('--record'in sys.argv)
