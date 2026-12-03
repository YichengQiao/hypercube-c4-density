#include <unistd.h>
#include <cuda.h>
static void chk(CUresult r){if(r!=CUDA_SUCCESS){const char*err;cuGetErrorString(r,&err);cerr<<err<<endl;exit(2);}}
struct Mem{
 CUdeviceptr p=0;size_t n=0;
 void room(size_t a){if(n<a){if(n)chk(cuMemFree(p));chk(cuMemAlloc(&p,a));n=a;}}
 template<class T>void set(const vector<T>&v){auto a=v.size()*sizeof(T);room(a);chk(cuMemcpyHtoD(p,v.data(),a));}
};
struct Card{
 CUcontext c;CUmodule m;CUfunction f;
 Mem pairs,tasks,hist,output;int count,cap=2000000;
 Card(const Data2&db,const char*file){
    chk(cuInit(0));CUdevice d;chk(cuDeviceGet(&d,0));
    chk(cuCtxCreate(&c,CU_CTX_SCHED_BLOCKING_SYNC,d));
    chk(cuModuleLoad(&m,file));chk(cuModuleGetFunction(&f,m,"prune"));
    count=db.pairs.size();vector<U>v;v.reserve(14*count);
    for(int d=0;d<12;d++)for(auto [i,j]:db.pairs)v.push_back(db.v[d>=6?j:i][d%6]);
    for(int d=0;d<2;d++)for(auto t:db.core)v.push_back(t>>(32*d));
    if(count)pairs.set(v);hist.room(4);output.room(cap*8);
 }
 template<class F>void pass(vector<Work>&t,F consume){
    if(!count)return;
    tasks.set(t);
    auto work=[&](auto &self,int lo,int hi)->void{
       assert(W(hi-lo)*count<=UINT_MAX);
       chk(cuMemsetD32(hist.p,0,1));
       void*args[]={&pairs.p,&tasks.p,&hist.p,&output.p,&cap,&lo,&count};
       chk(cuLaunchKernel(f,hi-lo,(count+1023)/1024,1,128,1,1,0,nullptr,args,nullptr));
       while(cuStreamQuery(0)==CUDA_ERROR_NOT_READY)usleep(300);chk(cuCtxSynchronize());
       U n;chk(cuMemcpyDtoH(&n,hist.p,4));
       if(n>U(cap)){int q=(lo+hi)/2;assert(lo<q);self(self,lo,q);self(self,q,hi);return;}
       vector<array<U,2>>v(n);
       if(n)chk(cuMemcpyDtoH(v.data(),output.p,n*8));
       for(auto [i,j]:v)consume(i,j);
    };
    work(work,0,t.size());
 }
};
