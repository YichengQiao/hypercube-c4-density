"""Rebuild every raw near record using the alternative greedy matching kernel."""
from control import *
def source():
    s=(D/'other.cu').read_text().split('extern "C"')[0]
    return s+'''
struct Task{B mask[6];int lo,hi,id,cap;};
template<int ...d>__device__ int simple(B*z){
    B a=0,b=0;(extend<d>(z,a,b),...);return __popc(a);
}
extern "C" __global__ void prune(B*low,Task*t,B*ids,B*len,B*out,int capacity,int start){
  int pos=start+blockIdx.x;
  B id=ids[2*pos],first=ids[2*pos+1];
  for(B p=threadIdx.x;p<2048;p+=blockDim.x){
     B j=p+first;if(j>=t[id].hi)return;
     B z[6];
     for(int d=0;d<6;d++)z[d]=low[1600000*d+j]&t[id].mask[d];
     if(simple<5,4,1,2,3,0>(z)>27||simple<4,2,0,1,3,5>(z)>27)continue;
     if(simple<1,3,4,0,2,5>(z)>27||simple<2,0,4,1,5,3>(z)>27)continue;
     if(simple<3,5,0,1,4,2>(z)>27||simple<0,5,4,3,2,1>(z)>27)continue;
     if(better<5,0,1,2,3,4>(z)>27||better<4,3,2,1,0,5>(z)>27)continue;
     if(better<2,3,5,4,1,0>(z)>27||better<0,4,5,2,1,3>(z)>27)continue;
     if(better<3,0,4,2,1,5>(z)>27||better<1,3,0,5,4,2>(z)>27)continue;
     B n=atomicAdd(len,1u);if(n<capacity){out[n*2]=id;out[n*2+1]=j;}
  }
}
'''
def check(d,ptx,record):
    w=time.monotonic();t=cpu()
    inputs=ck('cluster')
    for path,expected in inputs.items():assert stamp(d/path)==expected
    q=b''.join((d/'inputs').read_bytes().splitlines(True)[-9:])
    results=[]
    for k in range(9):
        exp=ck(f'v{k}')
        cmd=[d/'scan',d/'25-10',d/'26-10',str(k),'1','226',ptx]
        with tempfile.TemporaryFile(dir=d)as f:
            r=subprocess.run(cmd,input=q,stdout=f,stderr=subprocess.PIPE,check=True,timeout=220)
            size=f.tell();f.seek(0);sig=hashlib.file_digest(f,'sha256').hexdigest()
        v=list(map(int,r.stderr.splitlines()[k].split()))
        assert v[0]==exp['all'] and v[3:]==exp['refined']and exp['output']==[size,sig]
        results.append([v[0],v[1],v[2],v[4],sig])
        print(k,results[-1],cpu()-t,flush=True)
    lock(d,'again',results,t,w,record,ptx=stamp(ptx))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('--ptx',type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    if a.ptx:check(a.work,a.ptx,a.record)
    else:(a.work/'again.cu').write_text(source())

