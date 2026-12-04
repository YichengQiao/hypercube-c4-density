"""Verify receipts and physically test emitted inputs. Optional scalar role controls."""
from sweep import *
def load(name):
    return json.load(gzip.open(D/(name+'.gz')))
def worker(t):
    src=(D/'alternate.cpp').read_text().split('    int t[15],m=0;')[0]
    src=g.replace(src,'int main(){','int main(int argc,char**argv){')
    src=src[:src.index('void emit')] + src[src.index('void emit'):src.index('    for(int e:chosen)cout')].replace('return;','abort();')+'}\n'+src[src.index('int main('):]
    src+=r'''
    n=atoi(argv[1]);int b=atoi(argv[2]),m=14-n,z;long ct[3]={};
    cin.sync_with_stdio(false);cin.tie(0);
    while(cin>>z){
        chosen={z};for(int j=1;j<15;j++){if(!(cin>>z))abort();chosen.push_back(z);}
        r=chosen[m]/8; assert(chosen[m]%8==7&&r<128);
        for(int j=0;j<15;j++){
            int e=chosen[j];assert(e>=0&&e<2048&&!ff[e].empty());
            assert(j==m||(e%8<7&&(j<m)==(e>=1024)));
            assert(find(chosen.begin(),chosen.begin()+j,e)==chosen.begin()+j);
            if(j==m){
                assert(wt==b+m&&deg[128+r]<=2);ct[deg[128+r]]++;
            }
            toggle(e,1);assert(deg[e/8]<=4&&deg[hi(e)]<=4);
        }
        assert(deg[r]<=3);emit();
        for(int e:chosen)toggle(e,-1);
    }
    for(long j:ct)cout<<j<<" ";cout<<endl;
}'''
    (t/'physical.cpp').write_text(src);g.g.cc(t/'physical.cpp',t/'physical')
def run(t,n):
    st=g.cpu();geom=load('geo'+str(n));den=load('dens'+str(n))
    rows=geom['checked'];out=[]
    assert [x['b']for x in rows]==list(range(46-6*n,{5:30,6:28,7:22}[n]+1,2))
    for q,(b,parts)in zip(rows,den['checked'],strict=True):
        assert q['n']==n and q['b']==b and q['samples']==q['N']
        N=q['counts'][-1]
        assert [p[0]for p in parts]==list(range(0,N,8192))
        for i,l,a,last in parts:
            assert l==min(8192,N-i) and a[0]<=l and a[0]<=a[1]
            assert a[3]==[[j-i,ms]for j,w,ms,node,k in last]
            assert not any(k for j,w,ms,node,k in last)
        tail=sum(len(lst)for i,l,a,lst in parts)
        out.append([b,q['N'],N,*[sum(a[k]for i,l,a,last in parts)for k in range(3)],tail])
        if t:
            W=t/f'w{n}-{b}'
            with W.open('rb')as fp:
                hits=list(map(int,g.sp.check_output([t/'physical',str(n),str(b)],stdin=fp).split()))
            assert sum(hits)==N
            data=[];sha=hashlib.sha256()
            with W.open('rb')as fp:
                for i,l,a,last in parts:
                    lines=list(itertools.islice(fp,l));sha.update(b''.join(lines))
                    data.extend(lines[:32])
                    for j,w,ms,node,k in last:
                        assert list(map(int,lines[j-i].split()))==w
                        data.append(lines[j-i])
            assert sha.hexdigest()==q['output']
            res=[g.sp.check_output([t/'density'/tag,'roles'],input=b''.join(data))
                for tag in ['slow','switch']]
            assert res[0]==res[1]
            out[-1].extend([hits,len(data),g.g.sha(res[0])])
    print(n,[sum(a[k]for a in out)for k in range(1,7)],geom['cpu'],den['cpu'],flush=True)
    if t:write('audit'+str(n),out,st)
    else:assert [q[:7]for q in load('audit'+str(n))['checked']]==out
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1])if len(sys.argv)>1 else None
    if t:worker(t)
    ns=[int(x)for x in sys.argv[2:]if x.isdigit()]or [5,6,7]
    for n in ns:run(t,n)
