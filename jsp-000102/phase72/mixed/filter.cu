// Only a matching lower bound is used. A survivor gets an exact host check.
using U=unsigned int;
struct G {U edge[6];};
struct Entry {G near; int limit; int frame;};
template<int d>__device__ U flip(U v){
    if constexpr(d==0)return v;
    else {constexpr U s=1u<<(d-1), m=~0u/((1u<<s)+1);
        return ((v&m)<<s)|((v>>s)&m);}
}
template<int d>__device__ void take(G &g,U&x,U&y){
    U t=g.edge[d]&~x&~flip<d>(y);x|=t;y|=flip<d>(t);
}
template<int a,int b,int c,int d,int e,int f>__device__ bool exceeds(G &g,int lim){
    U x=0,y=0;
    take<a>(g,x,y);take<b>(g,x,y);take<c>(g,x,y);
    take<d>(g,x,y);take<e>(g,x,y);take<f>(g,x,y);
    return __popc(x)>lim;
}
extern "C" __global__ void prune(G*far,Entry*frames,int n,int offset,U *hist,U *pairs,int room){
    int f=blockIdx.x*blockDim.x+threadIdx.x;
    if(f>=n)return;
    G g=far[f];
    int j=offset+blockIdx.y;
    Entry s=frames[j];
    #pragma unroll
    for(int i=0;i<6;i++)g.edge[i]&=s.near.edge[i];
    int q=s.limit;
    if(exceeds<0,1,2,3,4,5>(g,q)||exceeds<5,4,3,2,1,0>(g,q))return;
    if(exceeds<3,1,4,0,5,2>(g,q)||exceeds<2,0,5,3,4,1>(g,q))return;
    if(exceeds<4,0,3,2,1,5>(g,q)||exceeds<1,3,5,2,0,4>(g,q))return;
    U k=atomicAdd(hist,1u);
    if(k<room){pairs[k*2]=f;pairs[k*2+1]=j;}
}
