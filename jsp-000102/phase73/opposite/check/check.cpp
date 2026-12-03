// build.py supplies the independent even-site graph reader and bipartite augmentation.
#include <cuda.h>
void need(CUresult a){if(a!=CUDA_SUCCESS){cerr<<"CUDA "<<int(a)<<endl;exit(3);}}
S sorted(S v){sort(v.begin(),v.end());return v;}
G flip(G a,int t){
 int r=t>>1;bool p=popcount(U(t))&1;
 for(int i=0;i<6;i++){
   int k=r^(p?((1<<i)>>1):0);U u=a[i];
   for(int s=1;s<=16;s*=2)if(k&s){U m=~0u/((1u<<s)+1);u=((u&m)<<s)|((u>>s)&m);}
   a[i]=u;
 }
 return a;
}
struct Row{W sel;G near[2];};
struct Query{G a;int k;};
struct Found{G x;Result z;};
template<int d> U swapaxis(U u){
    if constexpr(!d)return u;
    else{
        constexpr int s=1<<(d-1);constexpr U m=~0u/((1u<<s)+1u);
        return ((u&m)<<s)|((u>>s)&m);
    }
}
template<int d> void take(G g,U&u,U&v){
    U e=g[d]&u&swapaxis<d>(v);u^=e;v^=swapaxis<d>(e);
}
template<int...ds>bool reject(G g){
    U u=~0u,v=~0u;(take<ds>(g,u,v),...);return popcount(u)<5;
}
bool over(G a,G b){
    G g;for(int i=0;i<6;i++)g[i]=a[i]&b[i];
    return reject<0,1,2,3,4,5>(g)||reject<4,3,2,5,0,1>(g)
        ||reject<3,5,0,2,1,4>(g)||compute(g,g).count>27;
}
W cast(W m,int t){
    W v=0;for(int x=0;x<64;x++)if(m>>seat(x)&1)v|=1ull<<seat(x^t);return v;
}
bool harder(const Row&row,int side,Found a,Found b,int slack,W&by_union){
    set<W>one,two;
    W l=0,r=0;
    for(int t=0;t<64;t++){
       W x=cast(compute(flip(a.x,t),flip(row.near[side],t)).free,t)&row.sel;
       W y=cast(compute(flip(b.x,t),flip(row.near[1-side],t)).free,t)&row.sel;
       l|=x;r|=y;one.insert(x);two.insert(y);
    }
    for(auto x:one)for(auto y:two){
       W v=~(x&y);if(popcount(v)-compute(a.x,b.x,v).count+slack<37)return true;
    }
    if(!slack){
        W v=~(l&r);
        if(popcount(v)-compute(a.x,b.x,v).count<37){by_union++;return true;}
    }
    return false;
}
struct Perm{S v;array<int,32>point;};
vector<Perm>images;
using DB=map<S,vector<pair<G,int>>>;
vector<G>bank(DB&db,S goal,W mass){
  vector<G>out;W count=0;
  for(auto&[s,rs]:db){
    if(sorted(s)!=sorted(goal))continue;
    vector<Perm> good;
    for(auto&p:images){
       bool yes=true;for(int i=0;i<6;i++)if(goal[p.v[i]]!=s[i])yes=false;
       if(yes)good.push_back(p);
    }
    for(auto [a,n]:rs){
       count+=n*good.size();
       for(auto&p:good){
          G b{};
          for(int i=0;i<6;i++)for(U k=a[i];k;k&=k-1)b[p.v[i]]|=1u<<p.point[countr_zero(k)];
          out.push_back(b);
       }
    }
  }
  assert(!out.empty()&&count==720*mass);return out;
}
struct Buf{
  size_t n=0;CUdeviceptr ptr=0;
  void reserve(size_t x){
     if(x<=n)return;
     if(ptr)need(cuMemFree(ptr));
     n=x;need(cuMemAlloc(&ptr,n));
  }
  template<class T>void copy(const vector<T>&v){
     auto bytes=v.size()*sizeof(T);reserve(bytes);
     need(cuMemcpyHtoD(ptr,v.data(),bytes));
  }
};
struct GPU{
 CUmodule lib;CUcontext ctx;CUfunction fn;
 Buf data[2],jobs,count,out;
 int cap=1<<20;
 GPU(const char*ptx){
   CUdevice d;need(cuInit(0));need(cuDeviceGet(&d,0));need(cuCtxCreate(&ctx,CU_CTX_SCHED_BLOCKING_SYNC,d));
   need(cuModuleLoad(&lib,ptx));need(cuModuleGetFunction(&fn,lib,"test"));
   count.reserve(4);out.reserve(8*cap);
 }
 void load(int side,vector<G>&a){
    vector<U>words;words.reserve(6*a.size());
    for(int d=0;d<6;d++)for(auto&g:a)words.push_back(g[d]);
    data[side].copy(words);
 }
 template<class F>void run(int side,const vector<Query>&q,int w,F callback){
    if(q.empty())return;
    jobs.copy(q);
    W nb=((w+1023)/1024)*q.size();assert(nb<INT_MAX && 6ull*w<INT_MAX);
    auto chunk=[&](auto&self,int pos,int len)->void{
       need(cuMemsetD32(count.ptr,0,1));
       void *args[]={&data[side].ptr,&jobs.ptr,&count.ptr,&out.ptr,&w,&pos,&cap};
       need(cuLaunchKernel(fn,len,1,1,128,1,1,0,0,args,nullptr));
       U n;need(cuMemcpyDtoH(&n,count.ptr,4));
       if(n>U(cap)){
          assert(len>1);self(self,pos,len/2);self(self,pos+len/2,len-len/2);return;
       }
       vector<array<U,2>>v(n);
       if(n)need(cuMemcpyDtoH(v.data(),out.ptr,8*n));
       for(auto[a,b]:v){assert(a<q.size()&&b<U(w));callback(a,b);}
    };
    for(W i=0;i<nb;i+=262144)chunk(chunk,i,min<W>(nb-i,262144));
 }
};
int main(int argc,char**argv){
   assert(argc==7);
   ios::sync_with_stdio(false);cin.tie(nullptr);
   GPU dev(argv[1]);S v{0,1,2,3,4,5};
   do{
     Perm t{};t.v=v;
     for(int i=0;i<32;i++){
       int x=i*2+(popcount(U(i))&1);
       for(int d=0;d<6;d++)if(x>>d&1)t.point[i]|=(1<<v[d])>>1;
     }
     images.push_back(t);
   }while(next_permutation(v.begin(),v.end()));
   DB db[2];ifstream low("130b",ios::binary),high("132");assert(low&&high);
   array<U,8>rw;
   while(low.read((char*)rw.data(),32)){
      G g;copy_n(rw.begin(),6,g.begin());db[1][counts(g)].emplace_back(unpack(g),rw[6]);
   }
   G g;
   while(high>>g[0]){
       for(int i=1;i<6;i++)high>>g[i];int n;high>>n;assert(high);
       db[0][counts(g)].emplace_back(unpack(g),n);
   }
   string tag=argv[2];ifstream nr(tag),sp("s"+tag),log(argv[3]);assert(nr&&sp&&log);
   S req;for(int&i:req)nr>>i;
   vector<Row>rows;
   for(W h;nr>>h;){
       Row a{};for(int x=0;x<64;x++)if(!(h>>x&1))a.sel|=1ull<<seat(x);
       for(auto&g:a.near){for(auto&v:g)nr>>v;g=unpack(g);}
       for(int i=0;i<6;i++){int v;nr>>v;assert(v+req[i]==85&&v==counts(a.near[0])[i]+counts(a.near[1])[i]);}
       assert(nr&&popcount(a.sel)==51);rows.push_back(a);
   }
   using Stats=array<W,17>;map<int,Stats>ref;
   for(Stats v;log>>v[0];){for(int i=1;i<17;i++)log>>v[i];assert(log);ref[v[0]]=v;}
   int first=atoi(argv[4]),last=atoi(argv[5]),batch=atoi(argv[6]);assert(first>=0&&last>first&&batch>0);
   for(int shape=0;shape<last;shape++){
      W n;S h,l,x;sp>>n;for(int&i:h)sp>>i;for(int&i:x)sp>>i;
      for(int d=0;d<6;d++)l[d]=req[d]-h[d];assert(sp&&sorted(l)==x);
      if(shape<first)continue;
      bool compare=ref.count(shape);Stats expect{};
      if(compare){expect=ref.at(shape);assert(expect[3]==n&&expect[1]==rows.size());}
      else{
          expect[1]=rows.size();expect[3]=n;
          W total=0;for(auto &[v,t]:db[0])if(sorted(v)==sorted(h))for(auto&u:t)total+=u.second;
          auto p=sorted(h);W perm=1;while(next_permutation(p.begin(),p.end()))perm++;
          assert(total&&total%perm==0);expect[2]=total/perm;
      }
      vector<G> b[2]={bank(db[0],h,expect[2]),bank(db[1],l,expect[3])};
      for(int i=0;i<2;i++)dev.load(i,b[i]);
      Stats r{W(shape),rows.size(),expect[2],expect[3]};
      W retried=0,by_union=0;
      auto begin=chrono::steady_clock::now();
      for(int pos=0;pos<int(rows.size());pos+=batch){
        if(pos%1024==0 && pos)cerr<<"step "<<shape<<" "<<pos<<" "<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<" "<<r[8]<<" "<<r[14]<<" "<<r[16]<<endl;
        int nc=2*min(batch,int(rows.size())-pos);
        vector<array<vector<Found>,2>> opt(nc);
        for(int mode=0;mode<3;mode++){
           int k=(mode==1),j=4+3*mode;
           vector<Query> tasks; vector<int> mapid;
           for(int t=0;t<nc;t++){
              int cap=mode==0?22:mode==1?20:-1;
              if(mode!=0)for(auto &cur:opt[t][!k])cap=max(cap,43-cur.z.count);
              if(mode==2&&cap<=22)continue;
              G src=rows[pos+t/2].near[(t&1)^k];
              r[j]+=r[2+k];mapid.push_back(t);
              for(int z=0;z<64;z++)tasks.push_back({flip(src,z),cap});
           }
           vector<set<G>> got(nc);
           dev.run(k,tasks,b[k].size(),[&](int u,int seed){
               r[j+1]++;int t=mapid[u/64];G g=flip(b[k][seed],u%64);
               if(!got[t].insert(g).second)return;
               auto z=compute(g,rows[pos+t/2].near[(t&1)^k]);
               if(z.count>tasks[u].k||(mode==2&&z.count<=22))return;
               r[j+2]++;opt[t][k].push_back({g,z});
           });
        }
        for(int i=0;i<nc;i++){
          auto&high=opt[i][0];auto&low=opt[i][1];
          r[13]+=high.size()*low.size();
          sort(high.begin(),high.end(),[](auto&a,auto&b){return a.z.count<b.z.count;});
          for(auto&b:low)for(auto&a:high){
            int slack=43-a.z.count-b.z.count;if(slack<0)break;
            r[14]++;if(over(a.x,b.x))continue;
            r[15]++;W avail=~(rows[pos+i/2].sel&a.z.free&b.z.free);
            if(popcount(avail)-compute(a.x,b.x,avail).count+slack>=37){
              retried++;
              if(!harder(rows[pos+i/2],i%2,a,b,slack,by_union)){
                 r[16]++;cerr<<"OPEN "<<shape<<" "<<pos+i/2<<" "<<i%2<<" "<<slack;
                 for(G x:{a.x,b.x})for(auto t:x)cerr<<" "<<t;cerr<<"\n";
              }
            }
          }
        }
      }
      for(int i=0;i<17;i++)cout<<(i?" ":"")<<r[i];cout<<" "<<retried<<" "<<by_union<<endl;
      if(compare)for(int i=0;i<16;i++)if(i!=5&&i!=8&&i!=11)assert(r[i]==expect[i]);
   }
}
