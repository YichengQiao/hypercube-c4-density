// Invert the reduction. Build full signed maps; for each representative
// deposit every distinct image having the declared quota. No trit canonical key.
#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using Word=array<W,6>;
using M=array<int,192>;
using Q=array<int,6>;
struct Move{M slot;Q axis;};
template<typename T>T get(){T x;cin.read((char*)&x,sizeof(T));assert(cin);return x;}
int adj[64][64];
vector<pair<int,int>> edge;
Q quota(Word w){
    Q s{};
    for(int i=0;i<192;i++){
        int t=w[i/32]>>(2*(i%32))&3;assert(t<3);
        s[countr_zero(unsigned(edge[i].first^edge[i].second))]+=t;
    }
    return s;
}
Word moveWord(Word w,const M&m){
    Word y{};
    for(int i=0;i<192;i++){
        int j=m[i];y[j/32]|=(w[i/32]>>(2*(i%32))&3)<<(2*(j%32));
    }
    return y;
}
vector<Move> stab(W h,unordered_set<W>const&other){
    vector<Move> r;Q p={0,1,2,3,4,5};
    do{
        int im[64];
        for(int x=0;x<64;x++){
            int y=0;for(int j=0;j<6;j++)y|=(x>>j&1)<<p[j];im[x]=y;
        }
        for(int f=0;f<64;f++){
            W k=0;for(W w=h;w;w&=w-1)k|=W(1)<<(im[countr_zero(w)]^f);
            if(k!=h){assert(!other.count(k));continue;}
            Move m;m.axis=p;
            for(int j=0;j<192;j++){
                auto [x,y]=edge[j];m.slot[j]=adj[im[x]^f][im[y]^f];
            }
            r.push_back(m);
        }
    }while(next_permutation(p.begin(),p.end()));
    return r;
}
int main(){
   static_assert(sizeof(Word)==48);
   for(int x=0;x<64;x++)for(int y=x+1;y<64;y++)if(popcount(unsigned(x^y))==1){
       adj[x][y]=adj[y][x]=edge.size();edge.emplace_back(x,y);
   }
   assert(edge.size()==192);
   int n=get<W>();unordered_set<W>seen;
   for(int j=0;j<n;j++)assert(seen.insert(get<W>()).second);
   W orig[3]={},classes[3]={},steps=0;
   for(int j=0;j<n;j++){
       W h=get<W>();assert(seen.count(h));auto iso=stab(h,seen);
       int ncases=get<W>();set<Q>used;
       for(int z=0;z<ncases;z++){
           Q q;for(auto &x:q)x=get<W>();assert(used.insert(q).second);
           vector<int> retain;
           for(int f=0;f<(int)iso.size();f++){
              Q moved;for(int d=0;d<6;d++)moved[iso[f].axis[d]]=q[d];
              if(moved==q)retain.push_back(f);
              else assert(!used.count(moved)); // Inverse maps check either insertion order.
           }
           set<Word> both;
           for(int k=0;k<3;k++){
               W nr=get<W>(),ni=get<W>();orig[k]+=nr;classes[k]+=ni;
               set<Word> expected;
               for(W t=0;t<nr;t++){Word w=get<Word>();assert(both.insert(w).second);expected.insert(w);}
               for(W t=0;t<ni;t++){
                   Word w=get<Word>();assert(quota(w)==q);
                   W f=get<W>(),g=get<W>(),m=get<W>();assert(g==iso.size());
                   set<Word>got;
                   W mult=0;
                   for(auto p:retain){
                      Word out=moveWord(w,iso[p].slot);steps++;
                      mult+=(out==w);got.insert(out);
                   }
                   assert(m==mult&&got.size()==f&&f*m==retain.size());
                   for(auto word:got)assert(expected.erase(word));
               }
               assert(expected.empty());
           }
       }
   }
   assert(cin.get()==EOF);
   for(int j=0;j<3;j++)cout<<orig[j]<<" "<<classes[j]<<"\n";
   cout<<steps<<"\n";
}
