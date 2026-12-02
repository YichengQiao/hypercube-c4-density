#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Word=uint32_t;
struct Plane{
    array<array<unsigned char,256>,4> look{};
    explicit Plane(const array<Word,8>& cells){
        for(int block=0;block<4;block++)for(int w=0;w<256;w++)
            for(int i=0;i<8;i++)if(cells[i]&(Word(w)<<(8*block)))look[block][w]|=1<<i;
    }
    bool passes(Word w)const{
        int hits=look[0][w&255]|look[1][(w>>8)&255]|look[2][(w>>16)&255]|look[3][w>>24];
        return popcount(unsigned(hits))>=6;
    }
};
using U=uint64_t;
inline U next_set(U x){U low=x&-x,y=x+low;return y|(((x^y)>>2)/low);}
int main(){
    array<int,7> dir{};while(cin>>dir[0]){
        for(int i=1;i<7;i++)cin>>dir[i];
        vector<Plane> tests;set<array<Word,8>> seen;
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
            array<Word,8> cover{};Word visited=0;int n=0;
            for(int p=0;p<32;p++)if(!(visited>>p&1)){
                Word h=0;
                for(int x:{p,p^dir[i],p^dir[j],p^dir[i]^dir[j]})h|=Word(1)<<x;
                if(popcount(h)!=4)return 1;
                cover[n++]=h;visited|=h;
            }
            if(n!=8)return 2;
            if(seen.insert(cover).second)tests.emplace_back(cover);
        }
        auto allowed=[&](Word w){for(auto& t:tests)if(!t.passes(w))return false;return true;};
        U rooted=0,total=0;
        for(U x=(U(1)<<9)-1;x<(U(1)<<31);x=next_set(x)){
            total++;if(allowed(Word(x<<1)|1))rooted++;
        }
        U higher=0,n_higher=0;
        for(int v=1;v<32;v++){
            array<Word,16> orbit{};int count=0;
            for(int i=0;i<32;i++)if(i<(i^v))orbit[count++]=(Word(1)<<i)|(Word(1)<<(i^v));
            for(U y=31;y<65536;y=next_set(y)){
                Word w=0;for(U z=y;z;z&=z-1)w|=orbit[countr_zero(z)];
                n_higher++;higher+=allowed(w);
            }
        }
        if(total!=20160075||n_higher!=135408||rooted*32%10)return 3;
        cout<<tests.size()<<' '<<rooted<<' '<<higher<<' '<<rooted*32/10-higher<<'\n'<<flush;
    }
    return 0;
}
