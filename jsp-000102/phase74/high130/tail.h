struct Work{U m[14];};
template<int ...d> __device__ bool joint(U*x,U*y,U z,U w){
  U a=~0u,b=a,c=a,e=a;
  (strip<d>(x,a,b),...);(strip<d>(y,c,e),...);
  return __popc(a)+__popc(c)-__popc(a&c&z)-__popc(b&e&w)<=20;
}
extern "C" __global__ void prune(U*bank,Work*t,U*hist,U*out,int cap,int lo,int count){
   int id=lo+blockIdx.x,at=blockIdx.y*1024;
   for(int i=at+threadIdx.x;i<at+1024&&i<count;i+=blockDim.x){
     U x[6],y[6];
     #pragma unroll
     for(int d=0;d<6;d++){
        x[d]=bank[d*count+i]&t[id].m[d];y[d]=bank[(6+d)*count+i]&t[id].m[6+d];
     }
     U z=bank[12*count+i]&t[id].m[12], w=bank[13*count+i]&t[id].m[13];
     if(joint<1,0,2,4,5,3>(x,y,z,w)||joint<4,3,2,5,0,1>(x,y,z,w))continue;
     if(joint<5,2,1,4,0,3>(x,y,z,w)||joint<3,0,4,1,2,5>(x,y,z,w))continue;
     if(joint<2,4,0,5,1,3>(x,y,z,w)||joint<0,3,2,1,4,5>(x,y,z,w))continue;
     int l=improve<4,0,1,5,3,2>(x),r=improve<4,0,1,5,3,2>(y);
     if(l+r<=20)continue;
     l=min(l,improve<1,3,5,2,0,4>(x));r=min(r,improve<1,3,5,2,0,4>(y));
     if(l+r<=20)continue;
     l=min(l,improve<5,2,4,0,1,3>(x));r=min(r,improve<5,2,4,0,1,3>(y));
     if(l+r<=20)continue;
     U p=atomicAdd(hist,1U);if(p<cap){out[2*p]=id;out[2*p+1]=i;}
   }
}
