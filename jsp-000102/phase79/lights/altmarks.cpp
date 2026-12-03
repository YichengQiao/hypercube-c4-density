// Coarse admissibility and arbitrary physical-edge covers, with reverse axis order.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Wide=__uint128_t;
int weight(Wide b){return popcount(uint64_t(b))+popcount(uint64_t(b>>64));}
int first(Wide b){assert(b);return uint64_t(b)?countr_zero(uint64_t(b)):64+countr_zero(uint64_t(b>>64));}
struct Test{
    vector<array<int,4>> faces;vector<Wide> incidence;vector<Wide> sharing;
    array<Wide,15> hit{};
    Test(array<int,15>w):incidence(2048){
        array<int,2048> num;num.fill(-1);for(int j=0;j<15;j++)num[w[j]]=j;
        for(int axis=7;axis>=0;axis--)for(int other=axis-1;other>=0;other--)for(int x=255;x>=0;x--){
            int a=1<<axis,b=1<<other;if(x&(a|b))continue;
            array<int,4> f={8*x+axis,8*(x^a)+other,8*(x^b)+axis,8*x+other};
            if(all_of(f.begin(),f.end(),[&](int e){return num[e]<0;}))continue;
            assert(faces.size()<128);Wide z=Wide(1)<<faces.size();
            for(int e:f){incidence[e]|=z;if(num[e]>=0)hit[num[e]]|=z;}
            faces.push_back(f);
        }
        for(auto f:faces){Wide mask=0;for(int e:f)mask|=incidence[e];sharing.push_back(mask);}
    }
    bool covers(Wide b,int n)const{
        if(!b)return true;if(n==0)return false;
        if(weight(b)<=n)return true;
        Wide todo=b;int packing=0;
        while(todo){todo&=~sharing[first(todo)];if(++packing>n)return false;}
        int i=first(b);
        for(int e:faces[i])if(covers(b&~incidence[e],n-1))return true;
        return false;
    }
    void run(int cid,int mode){
        vector<Wide> meet(1<<15),parity(1<<15);vector<int> result;int preliminary=0;
        for(unsigned m=1;m<(1u<<15);m++){int q=countr_zero(m);meet[m]=meet[m^(1u<<q)]|hit[q];parity[m]=parity[m^(1u<<q)]^hit[q];}
        for(unsigned m=1;m<32767;m++){
            int r=popcount(m);if(r<5||r>7)continue;unsigned a=32767^m;
            Wide possiblefull=meet[m]&parity[a];Wide empty=parity[m]&~meet[a];
            if(weight(possiblefull)<1+3*r || weight(empty)<9)continue;
            preliminary++;
            if(mode>=1 && covers(empty,4))continue;
            if(mode>=2){
                bool undo=false;for(unsigned u=a;u&&!undo;u&=u-1)
                    undo=covers(possiblefull&~hit[countr_zero(u)],r-1);
                if(undo)continue;
            }
            result.push_back(m);
        }
        cout<<cid<<' '<<preliminary<<' '<<result.size();
        if(mode!=0)for(int m:result)cout<<' '<<m;cout<<'\n';
    }
};
int main(int argc,char**argv){int id;while(cin>>id){array<int,15>w;for(int&e:w)cin>>e;Test(w).run(id,stoi(argv[1]));}}

