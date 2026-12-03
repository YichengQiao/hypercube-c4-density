/* Minimum-direction construction of 131/132-edge square-free six-cubes.
   Rooted dense five-cubes are complete by the four-facet construction.
   Includes a size-only pilot; each exact-size crossing set is listed at a
   successful layer board. */
#define main smaller_catalogue_entry
#include "../../phase63/global/layers107.cpp"
#undef main
#include <map>
#include <chrono>
#include <fstream>
#include <string>
using Sig=std::array<unsigned char,5>;
struct Five { W word; std::array<unsigned short,16> nbr{}; Sig dirs{}; };
struct Transform {
    std::array<std::array<W,256>,10> table{};
    Transform(const Cube& g,const std::vector<int>& p){
        for(int j=0;j<10;j++) for(unsigned m=1;m<256;m++){
            auto [x,y]=g.edge[8*j+std::countr_zero(m)];
            int k=std::countr_zero(unsigned(p[x]^p[y]));
            table[j][m]=table[j][m&(m-1)] | W(1)<<g.slot[p[x]][k];
        }
    }
    W image(W w)const{W y=0;for(int i=0;i<10;i++,w>>=8)y|=table[i][unsigned(w)&255];return y;}
};
Five face(const Cube& g,W w){
    Five a{};a.word=w;
    for(int i=0;i<80;i++) if((w>>i)&1){auto [x,y]=g.edge[i];int p=std::popcount(unsigned(x))%2?y:x;
        a.nbr[p>>1]|=1<<((x^y^p)>>1);++a.dirs[i/16];}
    return a;
}
std::vector<W> roots54(const Cube& q5){
    Cube q3(3),q4(4);std::set<I> r3,b3,r4,b4,w4;
    for(I w=0;w<4096;w++)if(q3.free(w)){
        if(std::popcount(w)>=6)r3.insert(q3.rep(w));if(std::popcount(w)>=8)b3.insert(w);}
    lift(q3,q4,r3,b3,20,[&](W w){w4.insert(I(w));});
    for(auto w:w4)r4.insert(q4.rep(w));
    for(auto w:r4)if(std::popcount(w)>=22)for(int i=0;i<int(q4.morph.size());i++)b4.insert(q4.move(w,i));
    must(r4.size()==4651&&b4.size()==7752);std::set<W> out;
    lift(q4,q5,r4,b4,54,[&](W w){if(wt(w)==54)out.insert(w);});
    return {out.begin(),out.end()};
}
std::vector<Transform> generators(const Cube& g){
    std::vector<Transform> moves;
    for(int i=0;i<5;++i){std::vector<int> p(32);for(int x=0;x<32;++x)
        p[x]=i==4?(x^1):(((x>>i)^(x>>(i+1)))&1)?x^(3<<i):x;
        moves.emplace_back(g,p);}
    return moves;
}
int parityVertex(int i,int parity){return 2*i+((std::popcount(unsigned(i))+parity)&1);}
using Adj=std::array<unsigned short,16>;
bool admit(const Adj& rows,int cover){
    std::array<int,16> mates{};unsigned used=0,unmatched=0;int size=0;
    for(int i=0;i<16;i++){
        unsigned can=rows[i]&~used;
        if(can){int j=std::countr_zero(can);mates[j]=i;used|=1<<j;if(++size>cover)return false;}
        else unmatched|=1<<i;
    }
    auto augment=[&](auto&& self,int v,unsigned& visited)->bool{
        for(unsigned p=rows[v];p;p&=p-1){
            unsigned b=p&-p;if(visited&b)continue;visited|=b;int j=std::countr_zero(b);
            if(!(used&b)||self(self,mates[j],visited)){mates[j]=v;used|=b;return true;}
        }
        return false;
    };
    for(unsigned p=unmatched;p;p&=p-1){unsigned seen=0;
        if(augment(augment,std::countr_zero(p),seen)&&++size>cover)return false;}
    return true;
}
struct Walk{
    U pairs=0,good=0,words=0;
    bool pilot;int target;
    void emit(W a,W b,unsigned J){++words;if(!pilot)std::cout<<U(a)<<" "<<U(a>>64)<<" "<<U(b)<<" "<<U(b>>64)<<" "<<J<<"\n";}
    void examine(const Five&a,const Five&b,int size){
        ++pairs;Adj rows{};for(int i=0;i<16;i++)rows[i]=a.nbr[i]&b.nbr[i];
        if(!admit(rows,32-size))return;++good;
        // Each independent set chooses X in the even shore, then an arbitrary
        // subset of the odd vertices outside N(X), of the required size.
        auto choose=[&](auto&& self,int i,unsigned X,unsigned allowed,int need)->void{
            if(need<0||16-i+std::popcount(allowed)<need)return;
            if(i<16){self(self,i+1,X,allowed,need);
                self(self,i+1,X|(1<<i),allowed&~rows[i],need-1);return;}
            unsigned ex=0;
            for(unsigned p=X;p;p&=p-1)ex|=1u<<parityVertex(std::countr_zero(p),0);
            for(unsigned y=allowed;;y=(y-1)&allowed){
                if(std::popcount(y)==need){
                    unsigned J=ex;for(unsigned p=y;p;p&=p-1)J|=1u<<parityVertex(std::countr_zero(p),1);
                    emit(a.word,b.word,J);
                }
                if(!y)break;
            }
        };
        choose(choose,0,0,65535,size);
    }
};
int main(int argc,char**argv){
    must(argc==4);int target=std::stoi(argv[1]),stride=std::stoi(argv[2]);bool pilot=std::stoi(argv[3]);
    must((target==131||target==132)&&stride>0);
    Cube g(5);auto transforms=generators(g);
    std::vector<W> roots[57];std::map<Sig,std::vector<Five>> labels[57];
    U low,high;int k,s;
    while(std::cin>>k>>low>>high>>s){
        W w=(W(high)<<64)|low;must(wt(w)==k&&g.free(w));roots[k].push_back(w);
        std::set<W> orbit{w};std::vector<W> queue{w};
        for(std::size_t j=0;j<queue.size();j++){
            W x=queue[j];for(const auto&move:transforms){W y=move.image(x);if(orbit.insert(y).second)queue.push_back(y);}
        }
        must(int(orbit.size())==s);
        for(W y:orbit){auto f=face(g,y);labels[k][f.dirs].push_back(f);}
    }
    roots[54]=roots54(g);
    std::cerr<<"anchored "<<roots[54].size()<<" "<<roots[55].size()<<" "<<roots[56].size()<<"\n";
    for(int a=54;a<=56;a++)for(int b=a;b<=56;b++){
        int join=target-a-b;if(join>target/6 || b<55)continue;
        Walk walk{0,0,0,pilot,target};auto t=clock();
        for(std::size_t j=0;j<roots[a].size();j+=stride){
            auto A=face(g,roots[a][j]);
            for(auto& [spec,layers]:labels[b]){
                bool ok=true;for(int k=0;k<5;k++)if(A.dirs[k]+spec[k]<join){ok=false;break;}
                if(ok)for(auto&B:layers)walk.examine(A,B,join);
            }
        }
        std::cerr<<"case "<<a<<" "<<b<<" "<<join<<" "<<walk.pairs<<" "<<walk.good<<" "<<walk.words<<" "<<
              (double(clock()-t)/CLOCKS_PER_SEC)<<"\n";
    }
    return 0;
}
