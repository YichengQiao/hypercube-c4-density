"""Physical fresh masks and split/unsplit cross-check. Needs the primary builds."""
import sys,json,tempfile,resource,time,hashlib,subprocess as sp
from pathlib import Path
D=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def sec():
    q=resource.getrusage(-1)
    return time.process_time()+q.ru_utime+q.ru_stime
def physical(w):
    assert len(set(w))==len(w)==15
    fs={};d=[0]*256
    for j,e in enumerate(w):
        x,i=divmod(e,8)
        assert 0<=x<256 and not x>>i&1
        d[x]+=1;d[x+2**i]+=1
        for k in range(8):
            if k!=i:
                f=(min(k,i),max(k,i),x&~2**k)
                fs[f]=fs.get(f,0)|1<<j
    assert max(d)<=4
    for e in w:
        if e%8==7:assert max(d[e//8],d[e//8+128])<=3
    v=[0]*8;positive=0
    for (i,j,x),m in fs.items():
        if m.bit_count()%2:v[i]+=1;v[j]+=1
        else:positive|=m
    assert sum(v)==114 and min(v)==v[7]==13 and positive==32767
    ranks=[]
    for k in range(8):
        c=[0,0];a=[0,0]
        for e in w:
            x,i=divmod(e,8)
            if i==k:continue
            h=x>>k&1;a[h]+=1
            c[h]+=fs[min(k,i),max(k,i),x&~2**k].bit_count()%2==0
        assert v[k]+2*min(c)>=(17 if v[k]==13 else 15)
        if v[k]==13:ranks.append((15-sum(a),min(a)))
    assert ranks[-1]==min(ranks) and ranks[-1][0] in (2,3)
    return [m for m in fs.values()if m.bit_count()>1]
# Enumerate whole masks subject only to private full and union count conditions.
source=r'''
#include <bits/stdc++.h>
using namespace std;
int pc(int x){return popcount((unsigned)x);}
int main(){
    vector<int> roles;
    for(int j=1;j<32768;j++)if(pc(j)>=5&&pc(j)<=7)roles.push_back(j);
    int n;
    while(cin>>n){
        vector<int> faces(n);
        int one=0,two=0;
        for(auto& m:faces){cin>>m;two|=one&m;one|=m;}
        for(int m:roles){
            if(m&~two)continue;
            int a=0,b=0,r=0;
            for(int f:faces)if((m&f)&&pc(f&~m)%2){
                r++;
                if(pc(f&m)==1){b|=a&f&m;a|=f&m;}
            }
            if(r>=1+3*pc(m)&&b==m)cout<<m<<" ";
        }
        cout<<"\n";
    }
}'''

def compile(t,code,exe):
    sp.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',t/exe],
           check=True,input=code.encode())
def run(t):
    st=sec();info,h=json.loads((D/'large.json').read_bytes())['checked']
    w=(t/'large.txt').read_bytes();lines=w.splitlines()
    assert sha(w)==h and len(lines)==info[-1]
    for n,b in [(6,6),(6,8),(7,8)]:
        assert not sp.check_output([t/'upper',str(n),str(3*n-b//2)],stderr=sp.DEVNULL)
    args=[]
    for line in lines:
        faces=physical(list(map(int,line.split())))
        args.append(' '.join(map(str,[len(faces),*faces]))+'\n')
    sm=sp.check_output([t/'slow','roles'],input=w)
    assert sm==sp.check_output([t/'switch','roles'],input=w)
    ref={}
    for line in sm.splitlines():
        i,n,*a=map(int,line.split());assert len(a)==n+15
        ref[i]=set(a[15:])
    with tempfile.TemporaryDirectory()as td:
        scratch=Path(td);compile(scratch,source,'all')
        dat=sp.check_output([scratch/'all'],input=''.join(args).encode())
        rows=[];total=0
        for i,(line,r)in enumerate(zip(lines,dat.splitlines(),strict=True)):
            m=set(map(int,r.split()));assert ref.get(i,set())<=m
            if m:
                total+=len(m);rows.append(f'{i} {len(m)} '.encode()+line+b' '+r+b'\n')
        print(len(rows),total,sec()-st,flush=True)
        sys.path.insert(0,str(D.parents[1]/'phase80/connected'));import field
        compile(scratch,field.src.replace('defects==53','defects==57'),'field')
        y=sp.check_output([scratch/'field','1','24'],input=b''.join(rows))
        nodes=0
        for x,r in zip(rows,y.splitlines(),strict=True):
            i,n,k,*tail=map(int,r.split())
            assert [i,n]==list(map(int,x.split()[:2])) and not tail,(i,tail)
            nodes+=k
    checked=dict(input=h,charts=len(lines),reference_roles=sum(map(len,ref.values())),
                 role_hash=sha(sm),fresh_mask_hash=sha(dat),fresh_charts=len(rows),
                 fresh_masks=total,field_hash=sha(y),nodes=nodes,remaining=0)
    rep=dict(checked=checked,cpu=sec()-st,peak_child_KiB=resource.getrusage(-1).ru_maxrss)
    print(rep)
    f=D/'scalar.json'
    if '--record'in sys.argv:f.write_text(json.dumps(rep,indent=2)+'\n')
    else:assert checked==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
