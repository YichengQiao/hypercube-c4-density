// Alternative labelling by even endpoint with bit 0 dropped.
using U=unsigned;
struct Task{U m[6];int l,r,id,k;};
template<int d>__device__ U across(U v){
 if constexpr(!d)return v;
 else{constexpr int s=1<<(d-1);constexpr U lo=(~0U)/((1U<<s)+1);
      return ((v>>s)&lo)|((v&lo)<<s);}
}
template<int d>__device__ void strip(const U*g,U&a,U&b){
 U e=g[d]&a&across<d>(b);a-=e;b-=across<d>(e);
}
template<int...ds>__device__ int left(const U*g){
 U a=~0U,b=~0U;(strip<ds>(g,a,b),...);return __popc(b);
}
// Start with a greedy matching. Assign exposed left vertices to
// neighboring matched right vertices. Mark the old left endpoints
// of those assigned matched edges. Each such vertex that can claim
// a different free right site buys one extra match.
template<int d>__device__ void saveEdge(U*g,U*hit,U&x,U&y){
   hit[d]=x&g[d]&across<d>(y);x-=hit[d];y-=across<d>(hit[d]);
}
template<int...j>__device__ int improve(U*g){
   U x=~0u,y=~0u,hit[6];
   (saveEdge<j>(g,hit,x,y),...);
   U can=(...|(g[j]&across<j>(y)));
   U aim=(...|across<j>(can&hit[j]));
   U unused=aim;
   (strip<j>(g,x,unused),...);
   U old=(...|(hit[j]&across<j>(aim-unused)));
   (strip<j>(g,old,y),...);
   return __popc(y);
}
extern "C" __global__ void prune(U*bank,Task*t,U*chunks,U*hist,U*out,int cap,int start){
 int base=2*(start+blockIdx.x);
 int id=chunks[base],at=chunks[base+1],lo=32-t[id].k;
 for(int p=threadIdx.x;p<2048&&p+at<t[id].r;p+=blockDim.x){
     int i=at+p;U g[6];
     #pragma unroll
     #ifndef STRIDE
     #define STRIDE 4028288
     #endif
     for(int d=0;d<6;d++)g[d]=t[id].m[d]&bank[i+STRIDE*d];
     if(left<1,0,3,4,2,5>(g)<lo||left<5,2,4,3,0,1>(g)<lo)continue;
     if(left<4,2,1,5,0,3>(g)<lo||left<3,0,5,1,2,4>(g)<lo)continue;
     if(left<0,3,4,5,1,2>(g)<lo||left<2,1,5,4,3,0>(g)<lo)continue;
     if(improve<2,1,5,3,0,4>(g)<lo||improve<3,0,2,4,1,5>(g)<lo)continue;
     if(improve<5,1,4,0,3,2>(g)<lo)continue;
     auto k=atomicAdd(hist,1U);if(k<cap){out[k*2]=id;out[k*2+1]=i;}
 }
}
