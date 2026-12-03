#include <unordered_map>
using Profile=array<int,7>;
using Seeds=map<pair<int,int>,vector<V>>;
struct Layer {V h,upper,shore;};
struct Rooted {V edges;Profile axes;};
struct Anchor {
    vector<Rooted> words;
    unordered_map<int,V> pair_index;
};
int swapaxis(int x,int d) {
    if(((x>>d)^x)&1) x^=(1<<d)|1;
    return x;
}
int otherdir(int i,int d) { return i==0 ? d : (i==d ? 0 : i); }
int transform_edge(int e,int x,int d,bool back) {
    int v=back ? (swapaxis(e/8,d)^x) : swapaxis((e/8)^x,d);
    return encode(v,otherdir(e%8,d));
}
int pairkey(int a,int b) {if(a>b)swap(a,b);return 1024*a+b;}
Anchor make_anchors(const vector<V>& seeds) {
    set<V> shapes;
    array<int,7> order{0,1,2,3,4,5,6};
    do {
        int trans[128]{};
        for(int x=1;x<128;x++)trans[x]=trans[x&(x-1)]|(1<<order[countr_zero(unsigned(x))]);
        for(const V& word:seeds) for(int anchor:word) if(order[anchor%8]==0)
          for(int o:{anchor/8,other(anchor)}) {
            V copy;for(int e:word)copy.push_back(encode(trans[(e/8)^o],order[e%8]));
            sort(copy.begin(),copy.end());shapes.insert(copy);
          }
    } while(next_permutation(order.begin(),order.end()));
    Anchor ans;
    for(const V& w:shapes) {
        assert(w.front()==0);
        int id=ans.words.size(); ans.words.push_back({w,label(w).axes});
        for(int i=1;i<int(w.size());i++) for(int j=1;j<i;j++)ans.pair_index[pairkey(w[i],w[j])].push_back(id);
    }
    return ans;
}
V cut(const V& side) {
    array<bool,256> in{};for(int x:side)in[x]=true;
    V b;for(int x:side)for(int i=0;i<8;i++)if(!in[x^(1<<i)])b.push_back(encode(x,i));
    sort(b.begin(),b.end());return b;
}
V diff(const V& a,const V& b) {
    V d;set_symmetric_difference(a.begin(),a.end(),b.begin(),b.end(),back_inserter(d));return d;
}
// Return the best length attained by a cut on <=5 incident vertices, stopping at the requested bound.
// The offset counts unspecified edges, used only to reject via a concrete strict improvement.
int bestcut(const V& word,int offset,int goal,V *wit=nullptr) {
    array<int,256> degree{},incident{};
    V pts;for(int e:word)for(int x:{e/8,other(e)}){
        if(degree[x]++==0)pts.push_back(x);
        incident[x]|=1<<(e%8);
    }
    for(int x=0;x<256;x++)if(!degree[x]){int cnt=0;for(int i=0;i<8;i++)cnt+=degree[x^(1<<i)]>0;if(cnt>=5)pts.push_back(x); }
    sort(pts.begin(),pts.end(),[&](int a,int b){return degree[a]!=degree[b]?degree[a]>degree[b]:a<b;});
    int initial=int(word.size())+offset,best=initial;
    const int lb[]{0,8,14,20,24,30,34,38};array<int,7> S{};
    auto dfs=[&](auto&& self,int at,int m,int length,int total)->void {
        if(length<best){best=length;if(wit)wit->assign(S.begin(),S.begin()+m);}
        if(best<=goal||m==7)return;
        for(int j=at;j<int(pts.size());j++){
            int sum=total;bool possible=false;
            for(int k=1;k<=7-m && j+k<=int(pts.size());k++){
                sum+=degree[pts[j+k-1]];
                if(initial+lb[m+k]-2*sum<best)possible=true;
            }
            if(!possible)return;
            int x=pts[j],v=length+8-2*degree[x];
            for(int i=0;i<m;i++){int q=x^S[i];if(has_single_bit(unsigned(q)))v+=(incident[x]&q)?2:-2;}
            S[m]=x;self(self,j+1,m+1,v,total+degree[x]);if(best<=goal)return;
        }
    };
    dfs(dfs,0,0,initial,0);return best;
}
V original(const V& lower,const V& upper,const V& shore) {
    V w=lower;for(int e:upper)w.push_back(e+1024);for(int x:shore)w.push_back(encode(x,7));
    sort(w.begin(),w.end());return w;
}
