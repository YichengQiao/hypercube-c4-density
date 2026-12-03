// No matching optimum is assumed. Every augmenting path improves a valid matching.
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <bit>
using namespace std;
using Q=array<uint16_t,5>;
struct Six{int id,bit;array<uint32_t,6> dirs;};
int ins(int x,int i,int b=0){return x+((x>>i)<<i)+(b<<i);}
int del(int x,int i){return (x & ((1<<i)-1)) | ((x>>(i+1))<<i);}
Q cut(Six g,int b){
    Q r={};
    for(int j=0;j<5;++j){
        int d=j+(j>=g.bit);
        for(int u=0;u<16;++u)
            if(g.dirs[d]>>del(ins(ins(u,j),g.bit,b),d)&1)r[j]|=1u<<u;
    }
    return r;
}
int matching(Q x,Q y){
    uint32_t nb[32]={};
    for(int j=0;j<5;++j)for(unsigned w=x[j]&y[j];w;w&=w-1){
        unsigned a=ins(countr_zero(w),j),b=a+(1<<j);
        if(popcount(a)%2)swap(a,b);
        nb[a]|=1u<<b;
    }
    int back[32];fill_n(back,32,-1);
    uint32_t todo;
    auto dfs=[&](auto self,int a)->bool{
        while(nb[a]&todo){
            int z=countr_zero(nb[a]&todo);todo^=1u<<z;
            if(back[z]<0||self(self,back[z])){back[z]=a;return true;}
        }
        return false;
    };
    int s=0;
    for(int a=0;a<32;++a){
        todo=0xffffffffu;s+=dfs(dfs,a);
    }
    unsigned mask=0;
    for(int a=0;a<32;++a)if(back[a]>=0){assert(nb[back[a]]>>a&1);mask|=1u<<back[a];}
    assert(popcount(mask)==s);
    return s;
}
#include <map>
using P=array<int,5>;
struct Rot{
    P p;
    unsigned char v[32];
    uint16_t lookup[5][16];
    Rot(P a,int t):p(a){
        for(int i=0;i<32;++i){
            v[i]=t;
            for(int j=0;j<5;++j)if(i>>j&1)v[i]^=1<<a[j];
        }
        for(int j=0;j<5;++j)for(int x=0;x<16;++x)lookup[j][x]=1u<<del(v[ins(x,j)],a[j]);
    }
    Q act(Q g)const{
        Q r={};for(int j=0;j<5;++j)for(unsigned u=g[j];u;u&=u-1)r[p[j]]|=lookup[j][countr_zero(u)];
        return r;
    }
    uint32_t act(uint32_t mask)const{
        uint32_t r=0;
        for(;mask;mask&=mask-1)r|=1u<<v[countr_zero(mask)];
        return r;
    }
};
int inner(Q a,Q b,Q c,Q d,uint32_t shared){
    uint64_t nb[64]={};
    auto push=[&](unsigned x,unsigned y){
        if(popcount(x)%2)swap(x,y);
        nb[x]|=1ull<<y;
    };
    for(unsigned i=0;i<5;++i){
        for(unsigned w=a[i]&c[i];w;w&=w-1){
            unsigned x=ins(countr_zero(w),i);push(x,x+(1<<i));
        }
        for(unsigned w=b[i]&d[i];w;w&=w-1){
            unsigned x=32+ins(countr_zero(w),i);push(x,x+(1<<i));
        }
    }
    for(;shared;shared&=shared-1){int x=countr_zero(shared);push(x,x+32);}
    int back[64];fill_n(back,64,-1);
    uint64_t todo;
    auto dfs=[&](auto self,int x)->bool{
        while(nb[x]&todo){
            int z=countr_zero(nb[x]&todo);todo^=1ull<<z;
            if(back[z]<0||self(self,back[z])){back[z]=x;return true;}
        }
        return false;
    };
    int s=0;
    for(int i=0;i<64;++i){todo=~0ull;s+=dfs(dfs,i);}
    uint64_t mask=0;
    for(int i=0;i<64;++i)if(back[i]>=0){assert(nb[back[i]]>>i&1);mask|=1ull<<back[i];}
    assert(popcount(mask)==s);
    return s;
}
struct Near{int id,axis,side;Six A,B;};
int num(Q a){int m=0;for(auto v:a)m+=popcount(v);return m;}

int main(){
    Six roots[4];
    for(Six&g:roots){cin>>g.id>>g.bit;for(auto &v:g.dirs)cin>>v;}
    set<Q> bank;
    for(int l=0;l<11;++l){
        Q x;for(auto &u:x)cin>>u;
        array<int,5> p={0,1,2,3,4};
        do{
            for(int tr=0;tr<32;++tr){
                Q y={};
                for(int d=0;d<5;++d)for(unsigned u=x[d];u;u&=u-1){
                    int a=ins(countr_zero(u),d);int b=tr;
                    for(int j=0;j<5;++j)if(a>>j&1)b^=1<<p[j];
                    y[p[d]]|=1u<<del(b,p[d]);
                }
                bank.insert(y);
            }
        }while(next_permutation(p.begin(),p.end()));
    }
    assert(bank.size()==10160);
    vector<Rot> moves;P order={0,1,2,3,4};
    do{for(int t=0;t<32;++t)moves.emplace_back(order,t);}while(next_permutation(order.begin(),order.end()));
    vector<Near> near;
    Near root{};
    while(cin>>root.id>>root.axis>>root.side){
        root.A.bit=root.B.bit=5;
        for(auto &k:root.A.dirs)cin>>k;
        for(auto &k:root.B.dirs)cin>>k;
        near.push_back(root);
    }
    assert(near.size()==288);
    for(auto g:roots){
        cout<<g.id<<" "<<g.bit;
        vector<Q> cand[2];
        for(int side=0;side<2;++side){
            Q x=cut(g,side);
            int best=0,n=0;
            for(const auto& y:bank){
                int value=32-matching(x,y);
                if(value>best){best=value;n=0;cand[side].clear();}
                if(value==best){++n;cand[side].push_back(y);}
            }
            cout<<" "<<best<<" "<<n;
        }
        int good=0;map<P,vector<Q>> options;
        for(auto a:cand[0]) for(auto b:cand[1]){
            array<int,5> d;
            for(int i=0;i<5;++i)d[i]=popcount(a[i])+popcount(b[i])+popcount(g.dirs[i+(i>=g.bit)]);
            options[d].push_back(a);
            sort(d.begin(),d.end());
            good+=d==array<int,5>{41,43,45,45,45}||d==array<int,5>{43,43,43,45,45};
        }
        cout<<" "<<good;
        assert(cand[1].size()==1 && g.bit==5);
        Q x0=cut(g,0),x1=cut(g,1),y1=cand[1][0];
        long long considered=0,pass=0,obj=0,rem=0;
        for(auto r:near){
            P d;for(int i=0;i<5;++i)d[i]=85-popcount(r.A.dirs[i])-popcount(r.B.dirs[i]);
            Q A[2]={cut(r.A,0),cut(r.A,1)},B[2]={cut(r.B,0),cut(r.B,1)};
            for(const auto&f:moves){
                P target;for(int i=0;i<5;++i)target[f.p[i]]=d[i];
                auto it=options.find(target);if(it==options.end())continue;
                for(int s=0;s<2;++s){
                    ++considered;
                    int v=inner(f.act(A[s]),f.act(A[1-s]),x0,x1,f.act(r.A.dirs[5])&g.dirs[5]);
                    if(v+num(B[0])+num(B[1])-88>43)continue;
                    ++pass;v+=matching(f.act(B[1-s]),y1);
                    if(v+num(B[s])-44>43)continue;
                    for(auto y0:it->second){++obj;rem+=v+matching(f.act(B[s]),y0)<=43;}
                }
            }
        }
        cout<<" "<<considered<<" "<<pass<<" "<<obj<<" "<<rem;
        cout<<endl;
    }
}
