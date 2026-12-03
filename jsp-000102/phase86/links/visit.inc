// cp[i] is an exact loss on the common far chamber. Only zero aggregate
// slack allows forced sites to ban a link. Table entries are upper bounds.
using Span=pair<const Pl*,const Pl*>;
Span part[4];
struct Hit{const Pl*x;int cap;};
using Key=tuple<uintptr_t,uintptr_t,U,int>;
map<Key,shared_ptr<vector<Hit>>> cache;
size_t cost=0;
auto paircap=[&](const Pl*u,const Pl*v,U cut,int lo){
   U ban=cut&u->force&v->force;
   if(greedy(u->g,v->g,ban)<lo)return -1;
   // Reverse greedy: highest available neighbor first; reverse shore order.
   U avail=65535^(ban>>16),l=65535&~ban;
   int n=popcount(l);
   for(U w=l;w;){int i=31-countl_zero(w);w^=1u<<i;
      U x=u->g[i]&v->g[i]&avail;avail^=bit_floor(x);}
   if(n+popcount(avail)<lo)return -1;
   if(!ban)return bound(u->g,v->g);
   gr[0]=u->g;gr[1]=v->g;
   return Link(0,1).match(ban).cap;
};
int cp[4];
auto rec=[&](auto &rec,int rem,int slack,array<int,4>a)->bool{
    if(!rem){
       ++leaves;assert(m==4);
       if(!complete(far,link))return false;
       if(count>limit)return true;
       for(int h=0;h<4;h++)if(t.allow>>h&1){
          ++tests;if(complete(extra[h],links[h]))return true;
       }
       return false;
    }
    int id=-1;long best=LONG_MAX;
    for(int i=0;i<4;i++)if(!ch[i]){
       auto [p,e]=part[i];
       long n=e-p;
       // Prefer connected prefixes. Only order depends on this choice.
       if(rem<4&&!ch[i^1]&&!ch[i^2])continue;
       if(n<best)best=n,id=i;
    }
    assert(id>=0);
    auto [p,e]=part[id];
    if(rem==4){
       for(auto x=p;x!=e;++x){
          if(++count>limit)return true;
          ch[id]=x;
          if(rec(rec,rem-1,slack,a))return true;
          ch[id]=nullptr;
       }
       return false;
    }
    int j=id>>1,k=2+(id&1);
    const Pl*u=ch[id^1],*v=ch[id^2];
    int lo=quota[j]-a[j^1],other=quota[k]-a[k^1];
    if(!u||(v&&other>lo)){
       swap(j,k);swap(u,v);swap(lo,other);
    }
    assert(u&&lo>0);
    U cut=slack==0?link[j]:0;
    Key key={(uintptr_t)p,(uintptr_t)u,cut,lo};
    auto f=cache.find(key);
    shared_ptr<vector<Hit>> keep;
    if(f!=cache.end())keep=f->second;
    else{
       keep=make_shared<vector<Hit>>();
       for(auto x=p;x!=e;++x){
          if(++count>limit)return true;
          int b=paircap(u,x,cut,lo);
          if(b>=lo)keep->push_back({x,b});
       }
       cost+=128+sizeof(Hit)*keep->capacity();
       if(cost>64000000){cache.clear();cost=0;}
       cache.emplace(key,keep);
    }
    for(auto [x,c]:*keep){
       if(++count>limit)return true;
       auto b=a;b[j]=min(c,b[j]);
       if(v){
           b[k]=min(b[k],paircap(v,x,slack==0?link[k]:0,other));
           if(b[k]<other)continue;
       }
       ch[id]=x;
       if(rec(rec,rem-1,slack,b))return true;
       ch[id]=nullptr;
    }
    return false;
};
auto prices=[&](auto&self,int rem,int k)->bool{
    if(k==4)return rec(rec,4,rem,{t.C[0],t.C[1],t.C[2],t.C[3]});
    auto&b=bank[k][t.n[k]];
    for(int y=0;y<=rem;y++){
       cp[k]=t.L[k]+y;
       auto p=lower_bound(b.begin(),b.end(),cp[k],[](auto&x,int s){return x.score<s;});
       auto e=upper_bound(p,b.end(),cp[k],[](int s,auto&x){return s<x.score;});
       if(e==p)continue;
       part[k]={&*p,&*p+(e-p)};
       if(self(self,rem-y,k+1))return true;
    }
    return false;
};
