#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using Move=array<uint8_t,192>;
int pos[64][6],tail[192],axis[192];
vector<Move> group(W h){
    vector<Move> ret;
    array<int,6> p={0,1,2,3,4,5};
    do{
        int im[64]={};
        for(int x=1;x<64;x++)im[x]=im[x&(x-1)]^(1<<p[countr_zero((unsigned)x)]);
        for(W w=h;w;w&=w-1){
            int t=im[countr_zero(h)]^countr_zero(w);
            bool ok=true;
            for(W k=h;k;k&=k-1)if(!((h>>(im[countr_zero(k)]^t))&1)){ok=false;break;}
            if(!ok)continue;
            Move m;for(int i=0;i<192;i++)m[i]=pos[im[tail[i]]^t][p[axis[i]]];
            ret.push_back(m);
        }
    }while(next_permutation(p.begin(),p.end()));
    return ret;
}
int main(){
    int n=0;
    for(int x=0;x<64;x++)for(int d=0;d<6;d++)if(!(x>>d&1)){
        tail[n]=x;axis[n]=d; pos[x][d]=pos[x^(1<<d)][d]=n++;
    }
    W h;int m;
    while(cin>>h>>m){
        auto g=group(h);
        vector<string> words(m);
        map<string,int> lookup;
        for(int j=0;j<m;j++){
            cin>>words[j];assert(words[j].size()==192);
            assert(lookup.emplace(words[j],j).second);
        }
        for(int k=0;k<m;k++){
            if(!lookup.count(words[k]))continue;
            string s=words[k];int stab=0,mass=0;
            for(auto&t:g){
                string y=s;
                for(int i=0;i<192;i++)y[t[i]]=s[i];
                if(y==s)stab++;
                mass+=lookup.erase(y);
            }
            cout<<h<<' '<<k<<' '<<mass<<' '<<g.size()<<' '<<stab<<'\n';
        }
        assert(lookup.empty());
    }
}
