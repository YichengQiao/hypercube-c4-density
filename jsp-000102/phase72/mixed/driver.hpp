// This optional path supplies oriented 130-edge candidates to the exact CPU scan.
#include <cuda.h>
static void good(CUresult r){if(r!=CUDA_SUCCESS){const char *e;cuGetErrorString(r,&e);cerr<<e<<endl;exit(2);}}
struct Buffer {
    CUdeviceptr d;
    Buffer(size_t n){good(cuMemAlloc(&d,n));}
    ~Buffer(){cuMemFree(d);}
    void write(const void*p,size_t n){good(cuMemcpyHtoD(d,p,n));}
    void read(void*p,size_t n){good(cuMemcpyDtoH(p,d,n));}
};
struct Frame{G near;int cap,move;};
static_assert(sizeof(Frame)==32 && sizeof(G)==24);
struct Parallel{
    CUcontext context;CUmodule module;CUfunction filter;vector<Move> moves;
    Parallel(){
        good(cuInit(0));CUdevice device;good(cuDeviceGet(&device,0));
        good(cuCtxCreate(&context,CU_CTX_SCHED_BLOCKING_SYNC,device));
        good(cuModuleLoad(&module,getenv("FILTER_PTX")));
        good(cuModuleGetFunction(&filter,module,"prune"));
        V p={0,1,2,3,4,5};
        do{for(int j=0;j<64;j++)moves.emplace_back(p,j);}while(next_permutation(p.begin(),p.end()));
    }
    long run(G near,const Bank&b,const V&req,Map&best,const Map&other,Keep&keep){
        long count=0,pass=0;int room=4000000;
        Buffer output(room*8),hist(4);
        vector<G> words;
        for(auto &m:moves)words.push_back(m.push(near));
        for(auto &[v,list]:b){
            vector<Frame> frames;vector<V> keys;
            for(int j=0;j<46080;j+=64){
                V s;for(int i=0;i<6;i++)s[i]=v[moves[j].p[i]];
                auto it=other.find(sub(req,s));
                if(it==other.end())continue;
                int cap=43-it->second;
                if(cap<0)continue;
                keys.push_back(s);
                for(int t=0;t<64;t++)frames.push_back({words[j+t],cap,j+t});
            }
            if(frames.empty())continue;
            int n=list.size(),num=frames.size();
            count+=long(n)*num;
            Buffer far(n*sizeof(G)),states(num*sizeof(Frame));
            far.write(list.data(),n*sizeof(G));states.write(frames.data(),num*sizeof(Frame));
            auto part=[&](auto&&self,int pos,int len)->void{
                U found=0; hist.write(&found,sizeof(U));
                void *args[]={&far.d,&states.d,&n,&pos,&hist.d,&output.d,&room};
                good(cuLaunchKernel(filter,(n+127)/128,len,1,128,1,1,0,nullptr,args,nullptr));
                good(cuCtxSynchronize());hist.read(&found,sizeof(U));
                if(found>U(room)){
                    assert(len>1);
                    self(self,pos,len/2);self(self,pos+len/2,len-len/2);return;
                }
                vector<array<U,2>> hits(found);
                if(found)output.read(hits.data(),found*8);
                pass+=found;
                for(auto [i,j]:hits){
                    assert(i<U(n)&&j>=U(pos)&&j<U(pos+len));
                    auto x=frames[j];
                    int z=matching(x.near,list[i],x.cap);
                    if(z>x.cap)continue;
                    auto s=keys[j/64];
                    auto &q=best.try_emplace(s,32).first->second;
                    q=min(q,z);
                    keep[s].insert(moves[x.move].pull(list[i]));
                }
            };
            int batch=max(1,150000000/n);
            for(int j=0;j<num;j+=batch)part(part,j,min(num-j,batch));
        }
        cerr<<count<<" to "<<pass<<endl;
        return count;
    }
};
