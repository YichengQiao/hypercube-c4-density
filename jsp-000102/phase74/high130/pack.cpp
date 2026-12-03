#define SCAN
#include "calc.cpp"
using U=unsigned;
struct Raw{G l,h;W z;U q,p;};
using Key=pair<W,U>;using B=array<G,2>;
using Id=pair<W,vector<int>>;
int mass(const G&x){int k=0;for(U i:x)k+=popcount(i);return k;}
int pairmass(const G&a,const G&b){int k=0;for(int i=0;i<6;i++)k+=popcount(a[i]&b[i]);return k;}
void sub(G&a,const G&b){for(int i=0;i<6;i++)a[i]&=b[i];}
struct Item1{B c;vector<int>v;};
int main(int ac,char**av){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int minq=atoi(av[1]),minhalf=atoi(av[2]);
 array<int,6>p={0,1,2,3,4,5};do{for(int t=0;t<32;t++)T.emplace_back(p,t);}while(next_permutation(p.begin(),p.end()-1));
 map<Key,Id> cache;map<pair<U,U>,vector<int>>top;map<W,vector<B>>pool;
 R target{};
 vector<int> counts(250);
 long n=0,duplicate=0,all=0,simple=0;
 Raw a;
 while(cin.read((char*)&a,sizeof(a))){
    W h=U(~a.l[5])|(W(U(~a.h[5]))<<32);assert(popcount(h)==13);
    auto &k=cache[{h,a.q}];
    if(!k.first){
        auto &p=top[{U(h>>32),a.q}];
        if(p.empty()){
           R q;for(int i=0;i<5;i++)q[i]=(a.q>>(6*i))&63;R r=q;sort(r.begin(),r.end());
           if(target[0])assert(r==target);target=r;
           U best=~0u;
           for(int i=0;i<int(T.size());i+=32){
               bool ok=true;for(int j=0;j<5;j++)if(q[j]!=r[T[i].p[j]])ok=false;
               if(!ok)continue;
               for(int j=i;j<i+32;j++){U s=T[j].move(h>>32);if(s<best){best=s;p.clear();}if(s==best)p.push_back(j);}
           }
        }
        k.first=~0ull;for(int j:p){W m=T[j].move(h);if(m<k.first){k.first=m;k.second.clear();}if(m==k.first)k.second.push_back(j);}
        assert(!k.second.empty());
    }
    B b{},best;best[0].fill(~0u);best[1].fill(~0u);
    for(int i=0;i<5;i++){
       b[0][i]=(a.l[i]&65535u)|(a.h[i]<<16);
       b[1][i]=(a.l[i]>>16)|(a.h[i]&~65535u);
    }
    b[0][5]=a.z;b[1][5]=a.z>>32;
    for(int t:k.second){
      B s={T[t].push(b[0]),T[t].push(b[1])};
      if(s[0]>s[1])swap(s[0],s[1]);
      best=min(best,s);
    }
    pool[k.first].push_back(best);n++;
 }
 assert(cin.eof()&&!cin.gcount());
 for(auto&[h,v]:pool){
    sort(v.begin(),v.end());auto it=unique(v.begin(),v.end());duplicate+=v.end()-it;v.erase(it,v.end());
    vector<Item1>bins;
    for(int i=0;i<int(v.size());i++){
       B a=v[i];int k=-1,sw,score=minq-1;
       for(int j=bins.size()-1;j>=max(0,int(bins.size())-32);j--){
           for(int l=0;l<2;l++){
             int t=pairmass(bins[j].c[0],a[l]);if(t<minhalf)continue;
             int u=pairmass(bins[j].c[1],a[l^1]);
             if(u>=minhalf&&t+u>score){k=j;sw=l;score=t+u;}
           }
       }
       if(k<0)bins.push_back({a,{2*i}});
       else {auto&c=bins[k];sub(c.c[0],a[sw]);sub(c.c[1],a[1^sw]);c.v.push_back(2*i+sw);}
    }
    vector<bool>seen(v.size());
    for(auto &t:bins){
       all++;
       for(int k:t.v){int i=k/2,s=k&1;assert(!seen[i]);seen[i]=true;
          for(int d=0;d<2;d++)for(int j=0;j<6;j++)assert(!(t.c[d][j]&~v[i][s^d][j]));}
       cout<<h;for(auto g:t.c)for(U e:g)cout<<" "<<e;for(int d:target)cout<<" "<<d;cout<<" 37\n";
       counts[mass(t.c[0])+mass(t.c[1])]++;
    }
    assert(count(seen.begin(),seen.end(),true)==int(v.size()));
 }
 assert(cout);cerr<<n<<" "<<duplicate<<" "<<pool.size()<<" "<<all<<"\n";
 for(int i=0;i<250;i++)if(counts[i])cerr<<i<<":"<<counts[i]<<" ";cerr<<endl;
}
