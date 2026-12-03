#include <cuda.h>
static void check(CUresult r){if(r!=CUDA_SUCCESS){const char*err;cuGetErrorString(r,&err);cerr<<err<<endl;exit(2);}}
struct Buffer{
 CUdeviceptr p=0;size_t n=0;
 void room(size_t a){
    if(n<a){
       if(n)check(cuMemFree(p));
       check(cuMemAlloc(&p,a));n=a;
    }
 }
 template<class T>void fill(const vector<T>&v){auto a=v.size()*sizeof(T);room(a);check(cuMemcpyHtoD(p,v.data(),a));}
};
struct Filter{
 CUcontext c;CUmodule m;CUfunction f;
 Buffer bank,tasks,blocks,hist,output;
 int cap=2000000;
 Filter(const Data&b,const char*file){
    check(cuInit(0));CUdevice d;check(cuDeviceGet(&d,0));
    check(cuCtxCreate(&c,CU_CTX_SCHED_BLOCKING_SYNC,d));
    check(cuModuleLoad(&m,file));check(cuModuleGetFunction(&f,m,"prune"));
    vector<U>v;v.reserve(b.b.size()*6);
    for(int j=0;j<6;j++)for(auto g:b.b)v.push_back(g[j]);
    bank.fill(v);hist.room(4);output.room(cap*8);
 }
 template<class F>void pass(vector<Task>&t,F consume){
    vector<array<U,2>>blk;
    for(U i=0;i<t.size();i++)if(t[i].cap>=0)
       for(U j=t[i].lo;j<U(t[i].hi);j+=2048)blk.push_back({i,j});
    if(!blk.size())return;
    tasks.fill(t);blocks.fill(blk);
    auto work=[&](auto &self,int lo,int hi)->void{
       check(cuMemsetD32(hist.p,0,1));
       void*args[]={&bank.p,&tasks.p,&blocks.p,&hist.p,&output.p,&cap,&lo};
       check(cuLaunchKernel(f,hi-lo,1,1,128,1,1,0,nullptr,args,nullptr));
       while(cuStreamQuery(0)==CUDA_ERROR_NOT_READY)usleep(200);check(cuCtxSynchronize());
       U n;check(cuMemcpyDtoH(&n,hist.p,4));
       if(n>U(cap)){int q=(lo+hi)/2;assert(lo<q);self(self,lo,q);self(self,q,hi);return;}
       vector<array<U,2>>v(n);
       if(n)check(cuMemcpyDtoH(v.data(),output.p,n*8));
       for(auto [i,j]:v)consume(i,j);
    };
    for(int i=0;i<int(blk.size());i+=131072)work(work,i,min<int>(blk.size(),i+131072));
 }
};

