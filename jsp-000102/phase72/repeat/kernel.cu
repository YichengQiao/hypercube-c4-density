// Each edge is named at its odd vertex by its five low address bits.
using U=unsigned;
struct Matrix{U e[6];};struct Frame{Matrix q;int budget,index;};
template<int k>__device__ U toggle(U x){
 if constexpr(k==5)return x;
 else{constexpr int s=1<<k;constexpr U h=0xffffffffU/(1u+(1u<<s));
      return ((x&h)<<s)|((x>>s)&h);}
}
template<int k>__device__ void reserve(const Matrix&c,U &o,U &e){
 U free=c.e[k]&o&toggle<k>(e);o^=free;e^=toggle<k>(free);
}
template<int...ds>__device__ int left(const Matrix&c){
 U x=~0u,y=x;(reserve<ds>(c,x,y),...);return __popc(x);
}
extern "C" __global__ void prune(Matrix *atlas,Frame *frames,int len,int base,U *count,U *indices,int cap){
 U j=blockIdx.x*blockDim.x+threadIdx.x,i=base+blockIdx.y;if(j>=len)return;
 auto f=frames[i];Matrix c=atlas[j];for(int d=0;d<6;d++)c.e[d]&=f.q.e[d];
 int goal=32-f.budget;
 if(left<5,0,2,1,3,4>(c)<goal||left<4,3,1,2,0,5>(c)<goal)return;
 if(left<1,5,3,2,4,0>(c)<goal||left<0,4,2,3,5,1>(c)<goal)return;
 if(left<2,0,1,5,4,3>(c)<goal||left<3,4,5,1,0,2>(c)<goal)return;
 U n=atomicAdd(count,1u);if(n<cap){indices[n*2]=j;indices[n*2+1]=i;}
}
