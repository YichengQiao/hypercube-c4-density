#include <numeric>
#define main broad_main
#include "scan.cpp"
#undef main
#include <cstdlib>
#include <tuple>
long long nodes=0,budget=0,pl=0,charts=0,eligible=0;
bool capped=false;
vector<int> path;
bool reach(Bank& common,array<int,7>& fees,int remaining,int target){
 if(++nodes>budget){capped=true;return false;}
 Bank m;
 int val=matching(common,common,target+remaining+1,&m);
 if(val>target+remaining)return false;
 if(val<=target)return true;
 for(int d=0;d<7;d++)if(fees[d]){
    for(U w=m[d];w;w&=w-1){
        int q=countr_zero(w);U bit=U(1)<<q;
        common[d]^=bit;fees[d]--;path.push_back(64*d+q);
        if(reach(common,fees,remaining-1,target))return true;
        path.pop_back();fees[d]++;common[d]^=bit;
        if(capped)return false;
    }
 }
 return false;
}
int main(int argc,char** argv){
 if(argc!=3)return 2;int target=atoi(argv[1]);budget=atoll(argv[2]);
 int count;cin>>count;Bank base;for(auto& b:base)cin>>b;
 vector<Bank> lo(count);for(auto& a:lo)for(auto& b:a)cin>>b;
 array<int,7> z{0,1,2,3,4,5,6};
 do{
  array<int,64> vertex{};
  for(int q=0;q<64;q++){int x=q|((popcount(unsigned(q))&1)<<6);for(int i=0;i<7;i++)if(x>>i&1)vertex[q]|=(1<<z[i])&63;}
  for(int k=0;k<count;k++){
    array<int,7> sp{};
    for(int i=0;i<7;i++)sp[z[i]]=popcount(base[z[i]])+popcount(lo[k][i]);
    if(*min_element(sp.begin(),sp.end())<85||*max_element(sp.begin(),sp.end())<88)continue;
    Bank b[2]{};
    for(int i=0;i<7;i++){int d=z[i];for(U w=lo[k][i];w;w&=w-1)b[0][d]|=U(1)<<vertex[countr_zero(w)];b[1][d]=movebit(b[0][d],d);}
    for(unsigned t=0;t<64;t++){
     if(t){int d=countr_zero(t);for(auto& bs:b)for(auto& v:bs)v=movebit(v,d);}
     for(int par=0;par<2;par++){
       pl++;if(matching(base,b[par],target+6)>target+5)continue;
       eligible++;
       for(int h=0;h<7;h++)if(sp[h]>=88){
           charts++;Bank g;array<int,7> fees;
           for(int d=0;d<7;d++){g[d]=base[d]&b[par][d];fees[d]=sp[d]-85-3*(d==h);}
           assert(accumulate(fees.begin(),fees.end(),0)==5 && path.empty());
           if(reach(g,fees,5,target)){
               int gray=t^(t>>1);cout<<"FOUND "<<pl<<' '<<eligible<<' '<<charts<<' '<<nodes<<' '
                 <<k<<' '<<(gray|((par^(popcount(unsigned(gray))&1))<<6))<<' '<<h;
               for(int d:z)cout<<' '<<d;
               for(int e:path)cout<<' '<<e;cout<<'\n';return 0;
           }
           if(capped){cout<<"CAPPED "<<pl<<' '<<eligible<<' '<<charts<<' '<<nodes<<'\n';return 0;}
       }
     }
    }
  }
 }while(next_permutation(z.begin(),z.end()));
 cout<<"EXCLUDED "<<pl<<' '<<eligible<<' '<<charts<<' '<<nodes<<'\n';
}
