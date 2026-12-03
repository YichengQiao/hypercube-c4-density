#define main old
#include "../../phase72/mixed/audit.cpp"
#undef main
int main(int argc,char**argv){
 ifstream f(argv[1]);assert(f);unordered_map<U,int>id;
 vector<L>total;U h;int sz;L num;
 while(f>>h>>sz>>num){
   assert(popcount(h)==6&&num%2==0);
   int k=total.size();total.push_back(sz*num);int before=id.size();
   int p[]={0,1,2,3,4};
   do{
     for(int a=0;a<32;a++){
       U mask=0;for(U t=h;t;t&=t-1){
           int x=countr_zero(t);int y=a;
           for(int d=0;d<5;d++)y^=((x>>p[d])&1)<<d;
           mask|=1u<<y;
       }
       assert(id.try_emplace(mask,k).first->second==k);
     }
   }while(next_permutation(p,p+5));
   assert(int(id.size())-before==sz);
 }
 assert(f.eof()&&id.size()==906192);
 vector<L>mass(total.size());set<G>words;array<U,8>r;
 while(cin.read((char*)&r,sizeof(r))){
    G g;copy_n(r.begin(),6,g.begin());assert(edges(g)==129);legal(g,6);
    int d=-1;for(int i=0;i<6;i++)if(popcount(g[i])==26){assert(d<0);d=i;}
    assert(d>=0);
    auto c=classify<6>(g);
    assert(words.insert(c.word).second&&c.aut*r[6]==46080&&r[6]%6==0);
    mass[id.at(~g[d])]+=r[6]/6;
 }
 assert(!cin.gcount()&&mass==total);
 cout<<words.size()<<" "<<count_if(total.begin(),total.end(),[](L k){return k!=0;})<<" "<<accumulate(total.begin(),total.end(),0ull)<<"\n";
}
