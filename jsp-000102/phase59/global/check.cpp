// Exhaustive independent check of the two seven-vertex reductions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
int main() {
    int id[7][7]{};
    int index=0;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)id[i][j]=id[j][i]=index++;
    array<unsigned,128> equal{},forward{},backward{};
    for(int s=0;s<128;s++)for(int i=0;i<7;i++)for(int j=i+1;j<7;j++) {
        unsigned bit=1u<<id[i][j];
        bool a=(s>>i)&1,b=(s>>j)&1;
        if(a==b)equal[s]|=bit;
        if(a&&!b)forward[s]|=bit;
        if(!a&&b)backward[s]|=bit;
    }
    // Bit 1 is a positive sign. Normalize all six entries adjacent to vertex 0 to -1.
    vector<unsigned> surviving;
    map<int,int> energy_hist;
    for(unsigned free=0;free<(1u<<15);free++) {
        unsigned signs=free<<6;
        int maximum=-21;
        for(int s=0;s<128;s+=2)maximum=max(maximum,21-2*popcount(signs^equal[s]));
        energy_hist[maximum]++;
        if(maximum<=3)surviving.push_back(signs);
    }
    assert(surviving==vector<unsigned>{0});
    // In the resulting all-negative system one arrow is chosen on each pair.
    set<unsigned> balanced;
    int passing=0;
    for(unsigned tour=0;tour<(1u<<21);tour++) {
        array<int,7> out{};
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)out[(tour>>id[i][j])&1?i:j]++;
        bool regular=all_of(out.begin(),out.end(),[](int x){return x==3;});
        bool small=true;
        for(int s=0;s<128;s++) {
            int score=popcount(tour&forward[s])+popcount((~tour)&backward[s]);
            if(regular)assert(score==popcount((unsigned)s)*(7-popcount((unsigned)s))/2);
            if(score>=7) {small=false;break;}
        }
        assert(small==regular);
        if(small) {passing++;balanced.insert(tour);}
    }
    vector<int> sizes;
    while(!balanced.empty()) {
        unsigned tour=*balanced.begin();
        array<int,7> perm={0,1,2,3,4,5,6};
        set<unsigned> orbit;
        do {
            unsigned y=0;
            for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
                bool f=(tour>>id[i][j])&1;
                if((perm[i]<perm[j])==f)y|=1u<<id[perm[i]][perm[j]];
            }
            orbit.insert(y);
        } while(next_permutation(perm.begin(),perm.end()));
        for(auto t:orbit)assert(balanced.erase(t)==1);
        sizes.push_back(orbit.size());
    }
    sort(sizes.begin(),sizes.end());
    cout<<"{\"normalized_signs\":32768,\"weak_signs\":1,\"tournaments\":2097152,\"regular\":"
        <<passing<<",\"orbit_sizes\":[";
    for(size_t i=0;i<sizes.size();i++)cout<<(i?",":"")<<sizes[i];
    cout<<"],\"energy_histogram\":{";
    bool comma=false;
    for(auto [h,c]:energy_hist){if(comma)cout<<",";cout<<"\""<<h<<"\":"<<c;comma=true;}
    cout<<"}}\n";
}
