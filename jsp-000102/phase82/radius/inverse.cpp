// Classify the squares obtained by placing a lower repair against an upper copy.
#include "geometry.hpp"
#include "canonical.hpp"
#include "anchors.hpp"

int main(int argc, char** argv) {
    assert(argc == 5);
    const int crossing=stoi(argv[1]), lower_faces=stoi(argv[2]), upper_faces=stoi(argv[3]);
    const bool sizes=string(argv[4])=="sizes";
    const bool thirteen=string(argv[4])=="thirteen";
    const int threshold=thirteen?17:19;
    Seeds seeds; int n; cin>>n;
    while(n--) {
        int faces,k; cin>>faces>>k; V word(k); for(int& e:word) cin>>e;
        sort(word.begin(),word.end()); seeds[{faces,k}].push_back(word);
    }
    map<int,map<V,Layer>> layers;
    int v,a,b,k,l,s;
    while(cin>>v>>a>>b>>k>>l>>s) {
        assert(v==crossing && a==lower_faces && b==upper_faces);
        assert(k+l+s>=threshold);
        V shore(s); for(int& x:shore) cin>>x;
        int r=perimeter(shore), low=max(0,(r+l-k-v)/2);
        auto patterns=maps(shore);
        long long valid=0,shorter=0,passed=0;
        for(const V& B:seeds.at({b,l})) {
            array<int,128> deg{},links{};
            for(int e:B) for(int x:{e/8,other(e)}) { ++deg[x]; links[x]|=1<<(e%8); }
            auto place=[&](const V& S, int hits) {
                int h=r+l-2*hits;
                if(h<threshold-k || h>k+v)return;
                ++valid;
                if(bestcut(original({},B,S),k,threshold-2)<=threshold-2){++shorter;return;}
                array<bool,128> inside{}; for(int x:S) inside[x]=true;
                V bd;
                for(int x:S) for(int d=0;d<7;d++) if(!inside[x^(1<<d)])bd.push_back(encode(x,d));
                sort(bd.begin(),bd.end());V H=diff(bd,B);assert(int(H.size())==h);
                if(bestcut(H,k,threshold-2)<=threshold-2){++shorter;return;}
                ++passed; V key=Canon::canonical(H);
                auto &group=layers[k];auto it=group.find(key);
                if(it==group.end() || it->second.upper.size()+it->second.shore.size()>B.size()+S.size())
                    group[key]={H,B,S};
            };
            if(s==0){place({},0);continue;}
            V top(deg.begin(),deg.end());sort(top.rbegin(),top.rend());
            if(accumulate(top.begin(),top.begin()+s,0)<low)continue;
            for(int u=0;u<128;u++) if(s*deg[u]>=low) for(const auto& [root,unused]:patterns) {
                int hits=0;bool first=true;V S;
                for(int y:root){int x=y^u;S.push_back(x);hits+=deg[x];if(x<u && s*deg[x]>=low)first=false;}
                if(!first || hits<low)continue;
                for(int x:S)for(int y:S)if(has_single_bit(unsigned(x^y)) && (links[x]&(x^y)))--hits;
                place(S,hits);
            }
        }
        cout<<"board "<<valid<<" "<<shorter<<" "<<passed<<" "<<layers[k].size()<<"\n"<<flush;
    }
    set<V> out;
    long long joins=0, minimum=0, reduced=0, no15=0, remaining=0;
    for(auto& [k,group]:layers){
        auto anchor=make_anchors(seeds.at({lower_faces,k}));
        map<int,V> single;
        if(thirteen)for(int index=0;index<int(anchor.words.size());index++)
            for(int e:anchor.words[index].edges)if(e!=0)single[e].push_back(index);
        cout<<"upper "<<k<<" "<<group.size()<<" "<<anchor.words.size()<<"\n"<<flush;
        if(sizes) continue;
        for(const auto& [key,board]:group) {
            const V& H=board.h;int h=H.size(),needed=(h+k-crossing)/2;
            assert(2*needed==h+k-crossing && needed>=(thirteen?2:3) && needed<=k);
            auto up=label(H).axes;Profile letters{};for(int e:H)++letters[e%8];
            for(int i=0;i<h;i++){
                int x=H[i]/8,d=H[i]%8;V local;array<int,1024> id;id.fill(-1);
                for(int e:H){int g=transform_edge(e,x,d,false);id[g]=local.size();local.push_back(g);}
                for(int j=i+1;j<h;j++)for(int t=(thirteen?j:j+1);t<(thirteen?j+1:h);t++){
                    int key=thirteen?local[j]:pairkey(local[j],local[t]);
                    const V *pool=nullptr;
                    if(thirteen){auto it=single.find(key);if(it!=single.end())pool=&it->second;}
                    else{auto it=anchor.pair_index.find(key);if(it!=anchor.pair_index.end())pool=&it->second;}
                    if(!pool)continue;
                    for(int index:*pool){
                        auto& rooted=anchor.words[index];
                        int count=0;bool first=true;Profile proj=letters;
                        for(int e:rooted.edges){
                            int at=id[e];proj[otherdir(e%8,d)]+=(at<0?1:-1);
                            if(at<0)continue;
                            ++count;if(at<t && at!=i && at!=j) first=false;
                        }
                        if(!first || count!=needed)continue;
                        ++joins;bool ok=true;
                        for(int q=0;q<7;q++)if(proj[q]+up[q]+rooted.axes[otherdir(q,d)]<crossing)ok=false;
                        if(!ok)continue;
                        ++minimum;V A;for(int e:rooted.edges)A.push_back(transform_edge(e,x,d,true));
                        sort(A.begin(),A.end());
                        V repair=(h<=int(board.upper.size()+board.shore.size()))
                            ? original(A,H,{}) : original(A,board.upper,board.shore);
                        assert(thirteen || repair.size()<=25);
                        V side;int best=bestcut(repair,0,threshold-2,&side);
                        if(best<=threshold-2){++reduced;continue;}
                        if(best==21)++no15;
                        V T=side.empty()?repair:diff(repair,cut(side));
                        assert(thirteen||T.size()==19||T.size()>=21);out.insert(Canon::canonical(T));++remaining;
                    }
                }
            }
        }
    }
    cout<<"total "<<joins<<" "<<minimum<<" "<<reduced<<" "<<no15<<" "<<remaining<<" "<<out.size()<<"\n";
    for(const auto& w:out){cout<<"word";for(int e:w)cout<<' '<<e;cout<<'\n';}
}
