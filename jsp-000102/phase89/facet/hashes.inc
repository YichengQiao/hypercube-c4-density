struct Key{
    U x,y,z;
    bool operator==(Key const&)const=default;
 };
 struct Hasher{
    size_t operator()(Key const&v)const{
       return (v.x*0x9E3779B185EBCA87ULL)^(v.y*0x85EBCA77C2B2AE63ULL)^(v.z*0x165667B19E3779F9ULL);
    }
 };
 using Index=unordered_map<Key,vector<int>,Hasher>;
 Index tab[10][8];
 Key stamp(int d,int t,int mask,Cube const&g){
    auto part=[&](int n){return shelves[t].sign(2*order[n]+(mask>>n&1),g);};
    return {part(0),d>=2?part(1):0u,d==3?part(2):0u};
 }
 bool search(int d,int mask,Cube const&a,Cube const&e,int loss){
    if(d==4)return last(a,e,loss);
    int p=order[d];
    for(int b=0;b<2;b++){
       int k=2*p+b;Shelf &t=shelves[k];if(t.b.empty())continue;
       auto&idx=tab[k][mask];
       if(idx.empty()){
          for(int i=0;i<t.b.size();i++)idx[stamp(d,k,mask,t.b[i].g)].push_back(i);
       }
       auto f=idx.find(stamp(d,k,mask,a));if(f==idx.end())continue;
       for(int r:f->second){
           if(++test>36000000)return false;
           auto &u=t.b[r];Cube A=a,E=e;
           if(merge(A,E,u,k)&&!search(d+1,mask+(b<<d),A,E,max(loss,u.lo)))return false;
       }
    }
    return true;
 }
 bool run(){
    if(spilled)return false;
    for(int b=0;b<2;b++){
       Shelf &a=shelves[2*order[0]+b];
       for(auto &u:a.b)if(!search(1,b,u.g,domain[a.key],max(lo,u.lo)))return false;
       for(auto&k:tab)for(auto&t:k){Index w;swap(w,t);}
    }
    return true;
 }
