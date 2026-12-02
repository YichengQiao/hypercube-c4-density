// Local cube addresses in the author's Q3/Q4 edge order. Index 7 is unused.
std::vector<std::vector<int>> make_faces(int k) {
    const auto &es = k==3 ? q3.edges : q4.edges;
    std::vector<std::vector<int>> out;
    for(int dirs=0; dirs<128; ++dirs) if(__builtin_popcount((unsigned)dirs)==k) {
        std::array<int,4> axis{}; int next=0;
        for(int d=0; d<7; ++d) if(dirs&(1<<d)) axis[next++]=d;
        for(int base=0; base<128; ++base) if(!(base&dirs)) {
            std::vector<int> f;
            for(auto [x,y]:es) {
                int origin=base;
                for(int i=0; i<k; ++i) if(x&(1<<i)) origin |= 1<<axis[i];
                f.push_back(8*origin+axis[__builtin_ctz((unsigned)(x^y))]);
            }
            out.push_back(f);
        }
    }
    return out;
}

U face_word(const std::string &adj, const std::vector<int>& f) {
    U w=0;
    for(size_t i=0; i<f.size(); ++i) if((adj[f[i]/8]>>(f[i]%8))&1) w |= U(1)<<i;
    return w;
}

constexpr L missing = -(1LL<<59);
using Grid=std::vector<L>;
struct Item {int mult; Grid values;};
using Rectangle=std::array<std::array<L,10>,9>;

std::pair<L,L> envelope(const std::vector<Item>& parts, int desired) {
    // F(t)=t*desired+sum mult*max_j(values[j]-j*t) is convex in t.
    // Any integer t is a valid dual upper bound. Locate an integer minimizer.
    auto value=[&](L t) {
        I total=I(t)*desired;
        for(const Item &item:parts) {
            L b=missing;
            for(int j=0; j<(int)item.values.size(); ++j)
                if(item.values[j]!=missing) b=std::max(b, item.values[j]-j*t);
            need(b!=missing,"empty envelope");
            total+=I(item.mult)*b;
        }
        return total;
    };
    L lo=-(1LL<<43), hi=-lo;
    while(lo<hi) {
        L mid=lo+(hi-lo)/2;
        if(value(mid)<=value(mid+1)) hi=mid; else lo=mid+1;
    }
    return {lo,narrow(value(lo))};
}

void inspect_roots(const Inputs& in,const Tables& t,const Geometry& geom,
                   const std::array<int,4096>& canon,const std::vector<Grid>& maximum3,
                   const Grid& maximum4,const std::vector<Rectangle>& joint3) {
    auto f3=make_faces(3), f4=make_faces(4);
    need(f3.size()==560 && f4.size()==280,"facet incidence counts");
    std::map<U,L> scores;
    int id,normal;
    std::string str;
    while(std::cin>>id>>normal>>str) {
        need(normal==85 || normal==88,"normal count");
        need(str.size()==256,"Q7 adjacency");
        std::string a; int e=0; int cols[7]={};
        for(int x=0;x<128;++x) {
            int b=std::stoi(str.substr(2*x,2),nullptr,16);
            need(b<128,"7 axes");
            a+=char(b);
            e+=__builtin_popcount((unsigned)b);
            for(int d=0; d<7; ++d) if(!(x&(1<<d))) cols[d]+=(b>>d)&1;
        }
        e/=2;
        for(int x=0;x<128;++x) for(int d=0;d<7;++d)
            need(((a[x]^a[x^(1<<d)])&(1<<d))==0,"symmetric edge");
        std::map<int,int> freq;
        int sum3=0,sum4=0;
        for(const auto& f:f3) {
            U m=face_word(a,f);
            need(q3.legal(m),"illegal rooted Q3");
            ++freq[canon[m]]; sum3+=__builtin_popcount(m);
        }
        I fixed=0;
        for(const auto& f:f4) {
            U m=face_word(a,f);
            auto it=scores.find(m);
            if(it==scores.end()) it=scores.emplace(m,narrow(literal_score(m,in,t,geom))).first;
            fixed+=it->second; sum4+=__builtin_popcount(m);
        }
        need(sum3==15*e && sum4==20*e,"Q7 edge incidence sums");
        std::vector<Item> items;
        I marginal=0;
        for(auto [c,n]:freq) {
            items.push_back({n,maximum3[c]});
            marginal+=I(n)*(*std::max_element(maximum3[c].begin(),maximum3[c].end()));
        }
        auto [tv,mix]=envelope(items,35*normal);
        auto [tc,cap]=envelope({{280,maximum4}},20*(683-normal-e));
        // Coordinate minimization of a convex piecewise-linear price in two
        // integer multipliers. Every intermediate pair is already a valid proof.
        int other=15*(683-normal-e);
        L v=tv,w=0,joint=mix;
        for(int step=0;step<4;++step){
            std::vector<Item> proj;
            for(auto [c,n]:freq) {
                Grid g(step%2==0?10:9,missing);
                for(int k=0;k<9;++k)for(int d=0;d<10;++d){
                    L z=joint3[c][k][d]; if(z==missing)continue;
                    if(step%2==0)g[d]=std::max(g[d],z-v*k);
                    else g[k]=std::max(g[k],z-w*d);
                }
                proj.push_back({n,g});
            }
            L partial;
            if(step%2==0){std::tie(w,partial)=envelope(proj,other);joint=narrow(I(partial)+I(v)*35*normal);}
            else{std::tie(v,partial)=envelope(proj,35*normal);joint=narrow(I(partial)+I(w)*other);}
        }
        need(joint<=mix,"dual refinement");
        std::cout<<"ROOT "<<id<<" "<<normal<<" "<<e<<" "<<narrow(fixed)<<" "<<narrow(marginal)
                 <<" "<<tv<<" "<<mix<<" "<<tc<<" "<<cap<<" "<<narrow(fixed+mix+cap)
                 <<" "<<v<<" "<<w<<" "<<joint<<" "<<narrow(fixed+joint+cap)<<"\n";
    }
}

