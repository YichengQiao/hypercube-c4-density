#include "common.hpp"
#include "gpu.hpp"
using Info=map<V,vector<pair<G,int>>>;
using Stats=array<long,13>;
vector<Move> moves;
U translate(U v,int a){
 if(a&1)v=flip<0>(v);
 if(a&2)v=flip<1>(v);
 if(a&4)v=flip<2>(v);
 if(a&8)v=flip<3>(v);
 if(a&16)v=flip<4>(v);
 return v;
}
void add(vector<G>&out,Info&bank,V v){
 vector<G>z;
 for(auto &[s,rows]:bank){
    if(ordered(s)!=ordered(v))continue;
    vector<int> m;
    for(int k=0;k<720;k++){
       bool ok=true;for(int j=0;j<6;j++)if(s[j]!=v[moves[k].p[j]])ok=false;
       if(ok)m.push_back(k);
    }
    for(auto&[g,n]:rows){
      z.clear();
      for(int k:m){
        G a=moves[k].push(g);assert(spectrum(a)==v);
        for(int t=0;t<64;t++){
          G e;for(int j=0;j<6;j++)e[j]=translate(a[j],t^((popcount(U(t))%2)<<j));
          z.push_back(e);
        }
      }
      if(n<46080){
         sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());
      }
      assert(z.size()*720==n*m.size());
      out.insert(out.end(),z.begin(),z.end());
    }
 }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);
 int lo=atoi(argv[1]),hi=atoi(argv[2]),batch=atoi(argv[5]);
 V p{0,1,2,3,4,5};do{moves.emplace_back(p,0);}while(next_permutation(p.begin(),p.end()));
 Info low,high;
 ifstream a("130b",ios::binary),b("132"),spec(argv[3]);
 assert(a&&b&&spec&&lo>=0&&lo<hi&&batch>0);G g;
 array<U,8>w;
 while(a.read((char*)w.data(),32)){copy_n(w.begin(),6,g.begin());low[spectrum(g)].push_back({g,w[6]});}
 while(b>>g[0]){for(int i=1;i<6;i++)b>>g[i];int n;b>>n;assert(b);high[spectrum(g)].push_back({g,n});}
 V req;for(auto&x:req)cin>>x;
 vector<Row>rows;for(Row r;r.read();){assert(req==r.req);rows.push_back(r);}
 int k=0;
 while(k<hi){
    int n;V v,s;spec>>n;for(int&i:v)spec>>i;for(int&i:s)spec>>i;assert(spec);
    if(k++<lo)continue;
    V y=sub(req,v);assert(ordered(y)==s);
    Data bank;bank.b.reserve(n+3375360);add(bank.b,high,v);
    int highn=bank.b.size();assert(highn>0);
    add(bank.b,low,y);assert(int(bank.b.size())==highn+n);
    Filter dev(bank,argv[4]);Stats totals{};
    for(int start=0;start<int(rows.size());start+=batch){
      int l=min(batch,int(rows.size())-start)*2;
      vector<vector<Sheet>>q(l),r(l);
      vector<int>m(l,23),z(l,100);
      for(int mode=0;mode<3;mode++){
         vector<Task>tasks;
         for(int j=0;j<l;j++){
            auto&x=rows[start+j/2];int cap=mode==0?22:mode==1?43-m[j]:43-z[j];
            if(mode==2&&cap<=22)continue;
            tasks.push_back({x.q[(j%2)^(mode==1)],mode==1?highn:0,mode==1?highn+n:highn,j,cap});
            totals[3*mode]+=mode==1?n:highn;
         }
         dev.pass(tasks,[&](int idx,int h){
             totals[3*mode+1]++;
             auto&t=tasks.at(idx);assert(h>=t.lo&&h<t.hi);
             Sheet f(bank.b[h],t.q);int j=t.id;
             if(f.cost>t.cap||(mode==2&&f.cost<=22))return;
             totals[3*mode+2]++;
             if(mode==1){z[j]=min(z[j],f.cost);r[j].push_back(f);}
             else{m[j]=min(m[j],f.cost);q[j].push_back(f);}
         });
      }
      for(int j=0;j<l;j++){
         auto&x=rows[start+j/2];Checks c;
         sort(q[j].begin(),q[j].end(),[](const Sheet&a,const Sheet&b){return a.cost<b.cost;});
         for(auto&v:r[j])for(auto&u:q[j]){
           if(u.cost+v.cost>43)break;
           c.check(u,v,x.H);
         }
         c.tests=q[j].size()*r[j].size();
         if(c.failed)cerr<<"row "<<k-1<<" "<<start+j/2<<" "<<j%2<<endl;
         totals[9]+=c.tests;totals[10]+=c.fit;totals[11]+=c.room;totals[12]+=c.failed;
      }
    }
    check(cuCtxDestroy(dev.c));
    cout<<k-1<<" "<<rows.size()<<" "<<highn<<" "<<n;
    for(auto x:totals)cout<<" "<<x;cout<<endl;
 }
}
