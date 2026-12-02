#pragma push_macro("main")
#undef main
#define main two_dimensional_entry
#include "sections.cpp"
#pragma pop_macro("main")
#include <cassert>
struct WordMap {
    array<array<Word,256>,4> tab{};
    void setup(const array<int,32>& to){
        for(int j=0;j<4;j++)for(int s=1;s<256;s++)
            tab[j][s]=tab[j][s&(s-1)] | (Word(1)<<to[8*j+countr_zero(unsigned(s))]);
    }
    Word operator()(Word w)const{return tab[0][w&255]|tab[1][w>>8&255]|tab[2][w>>16&255]|tab[3][w>>24];}
};
array<WordMap,32> tr;
struct Cell{
    array<array<unsigned short,256>,4> tab{};
    explicit Cell(const vector<int>& vertices){
        for(int j=0;j<4;j++)for(int s=1;s<256;s++){
            int t=countr_zero(unsigned(s))+8*j;unsigned short b=0;
            for(int k=0;k<int(vertices.size());k++)if(vertices[k]==t)b|=1<<k;
            tab[j][s]=tab[j][s&(s-1)]|b;
        }
    }
    int get(Word w)const{return tab[0][w&255]|tab[1][w>>8&255]|tab[2][w>>16&255]|tab[3][w>>24];}
};
int member(Word w,const vector<WordMap>& maps){
    for(Word s=w&~Word(1);s;s&=s-1)if(tr[countr_zero(s)](w)<=w)return 0;
    int stab=0;
    for(auto& f:maps){
        Word u=f(w);
        for(Word t=u;t;t&=t-1){
            Word v=tr[countr_zero(t)](u);
            if(v<w)return 0;
            stab+=v==w;
        }
    }
    return stab;
}
int main(){
    array<vector<int>,5> caps;
    for(int d=1;d<=4;d++){caps[d].resize(1<<(1<<d));for(int& v:caps[d])cin>>v;}
    for(int t=0;t<32;t++){array<int,32> a;for(int i=0;i<32;i++)a[i]=i^t;tr[t].setup(a);}
    array<int,7> dir{};
    for(int typ;cin>>typ;){
        for(int& v:dir)cin>>v;
        array<int,128> q{};for(int i=1;i<128;i++)q[i]=q[i&(i-1)]^dir[countr_zero(unsigned(i))];
        int n;cin>>n;vector<WordMap> linear(n);
        for(auto& f:linear){array<int,32> a;for(int& z:a)cin>>z;f.setup(a);}
        vector<Plane> planes;set<array<Word,8>> names;
        array<vector<vector<Cell>>,5> boxes;
        for(int axes=1;axes<128;axes++){
            int d=popcount(unsigned(axes));if(d<2||d>4)continue;
            vector<int> shifts;for(int x=0;x<128;x++)if(!(x&~axes))shifts.push_back(x);
            if(d==2){
                set<Word> parts;
                for(int i=0;i<32;i++){Word h=0;for(auto s:shifts)h|=Word(1)<<(i^q[s]);parts.insert(h);}
                assert(parts.size()==8);array<Word,8> cover;copy(parts.begin(),parts.end(),cover.begin());
                if(names.insert(cover).second)planes.emplace_back(cover);
            }else{
                vector<Cell> cells;
                for(int x=0;x<128;x++)if(!(x&axes)){
                    vector<int> v;for(int s:shifts)v.push_back(q[x^s]);cells.emplace_back(v);
                }
                boxes[d].push_back(std::move(cells));
            }
        }
        array<long long,5> num{},label{};
        for(U c=511;c<(U(1)<<31);c=next_set(c)){
            Word w=Word(c<<1)|1;
            if(!all_of(planes.begin(),planes.end(),[&](auto& t){return t.passes(w);}))continue;
            int stab=member(w,linear);if(!stab)continue;
            int factor=32*n/stab;assert(32*n%stab==0);++num[2];label[2]+=factor;
            bool ok=true;
            for(int d=3;d<=4&&ok;d++){
                for(auto& partition:boxes[d]){
                    int score=0;for(auto& cell:partition)score+=caps[d][cell.get(w)];
                    if(score<85*d){ok=false;break;}
                }
                if(ok){num[d]++;label[d]+=factor;}
            }
            if(ok)cout<<"R "<<typ<<' '<<w<<' '<<factor<<'\n';
        }
        cout<<"S "<<typ;for(int d=2;d<=4;d++)cout<<' '<<num[d]<<' '<<label[d];cout<<'\n'<<flush;
    }
    return 0;
}
