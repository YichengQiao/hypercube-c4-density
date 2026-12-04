using Bnk=vector<Pl>;
Link rel(Graph a,Graph b){gr[0]=a;gr[1]=b;return Link(0,1);}
struct Row{int a,b,c,d;};
vector<vector<Graph>>banks;
long candidates=0,steps=0,stop=500000;
void prepB(){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 gr.resize(2);
 int nb;cin>>nb;vector<V>book(nb);map<V,int>idx;
 for(int j=0;j<nb;j++){for(int&v:book[j])cin>>v;idx[book[j]]=j;}
 banks.resize(nb);
 for(gap=0;gap<=2;gap++){
    seen.clear();small.clear();
    for(U u=1;u<65536;u++)if(popcount(u)>=2&&popcount(u)<=4)lessChart(u);
    if(gap==2){
       int n;cin>>n;
       while(n--){
          G a;for(auto&x:a)cin>>x;
          for(int i=0;i<5;i++)if(popcount(a[i])==11){
             V p{0,1,2,3,4};swap(p[4],p[i]);small.insert(Move(p,0).apply(a));
          }
       }
    }
    for(G v:small)for(int k=0;k<768;k+=32){
       auto w=ops[k].apply(v);if(!idx.count(spec(w)))continue;
       banks[idx[spec(w)]].push_back(graph(w));
    }
 }
 for(auto&b:banks){sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());}
}
struct Eval{
 Graph far[2];
 U link=0;int ID,target,hi,lo;
 vector<Row> rows;long tried=0,tests=0;
 Eval(int ID):ID(ID){
    int n;cin>>n>>target>>hi>>lo;
    for(auto &a:far){G g;for(auto&x:g)cin>>x;a=graph(g);}
    U r;cin>>r;for(int j=0;j<32;j++)if(r>>xx(j)&1)link|=1u<<j;
    rows.resize(n);for(auto&u:rows)cin>>u.a>>u.b>>u.c>>u.d;
    assert(cin);
 }
 Bnk build(int i,int j,int quota){
    Bnk out;assert(!banks[j].empty());
    // VECTORS
    for(Graph ground:banks[j]){
       Graph images[32];bool ready=false;
       // PACKED
          int h=32-bound(x,far[i]);
          if(h>quota)continue;
          out.push_back({x,UINT_MAX,short(h),(unsigned short)i});
          if(out.size()>100000){tests=stop+1;return out;}
       }
    }
    candidates+=out.size();
    sort(out.begin(),out.end(),[](auto &a,auto &b){return tie(a.score,a.g)<tie(b.score,b.g);});
    out.erase(unique(out.begin(),out.end(),[](auto &a,auto &b){return a.g==b.g;}),out.end());
    return out;
 }
 U force(Pl const&a){
    if(a.force==UINT_MAX)a.force=rel(a.g,far[a.chamber]).match(0).force;
    return a.force;
 }
 int find(){
   int best=hi+1;
   for(auto u:rows){
       if(u.c+u.d>=best)continue;
       auto A=build(0,u.a,best-1-u.d);if(tests>stop)return lo;if(A.empty())continue;
       auto B=build(1,u.b,best-1-A.front().score);if(tests>stop)return lo;if(B.empty())continue;
       for(auto &a:A){
          if(a.score+B.front().score>=best)break;
          for(auto &b:B){
             int cost=a.score+b.score;
             if(cost>=best)break;
             if(++tests>stop)return lo;
             if(greedy(a.g,b.g,0)<target||bound(a.g,b.g)<target)continue;
             U ban=link&force(a)&force(b);
             auto r=rel(a.g,b.g).match(ban);
             if(r.cap<target)cost++;
             else if(r.cap==target&&(
              rel(a.g,far[0]).match(link&r.force&b.force).cap<32-a.score||
              rel(b.g,far[1]).match(link&r.force&a.force).cap<32-b.score))cost++;
             best=min(best,max(lo,cost));if(best==lo)return lo;
          }
       }
   }
   return best;
 }
};
int main(){prepB();
 int ID;while(cin>>ID){
   Eval e(ID);candidates=0;
   auto score=e.find();
   cout<<ID<<" "<<score<<" "<<e.tests<<" "<<candidates<<endl;
 }
}
