"""Complete physical extensions at minimum loss zero and with a neighbour."""
from alone import *
def run(t):
    t0=cpu()
    s=(D/'../arms/geo.py').read_text().split('def build(t):')[1].split("    (t/'g.cpp')")[0]
    env={'J':D.parents[1]}
    exec('if True:'+s,env)
    s=replace(env['s'],' && dir[7]==5','')+"""int main(){
     geometry();
     int w[15];long before=0;
     while(cin>>w[0]){
       int f[16384]={},sz[8][2]={},dir[8]={},deg[256]={};bool used[2048]={};
       for(int i=0;i<14;i++){
           if(i)cin>>w[i];
           int e=w[i];used[e]=1;deg[e/8]++;deg[endv(e)]++;
           for(int q:squares[e]){int c=(++f[q]%2?1:-1);dir[q/2048]+=c;dir[q/256%8]+=c;}
           for(int d=0;d<8;d++)if(d!=e%8)++sz[d][e>>(d+3)&1];
       }
       assert(accumulate(dir,dir+8,0)==96);
       for(int e:all_edges){
           int k=e%8;
           if(used[e]||deg[e/8]==4||deg[endv(e)]==4)continue;
           bool skip=false,touch=false;
           for(int a:squares[e]){skip|=f[a]&1;touch|=f[a]>0;}
           if(skip||!touch)continue;
           ++before;
           for(int d=0;d<8;d++){
               int h=dir[d]+1+6*(k==d);
               if(h<5 || h+2*min(sz[d][0]+(k!=d&&!(e>>(d+3)&1)),sz[d][1]+(k!=d&&(e>>(d+3)&1)))<15)skip=true;
           }
           if(skip)continue;
           w[14]=e;inspect(w);
       }
     }
     cerr<<before<<" "<<N<<" "<<G<<" "<<signatures.size()<<endl;
    }
    """
    cc(t,'zero',s)
    src=(t/'w14').read_bytes()
    assert g.sha(src)==json.loads((D/'alone.json').read_text())['checked'][1]
    q=sp.run([t/'zero'],input=src,capture_output=True,check=True)
    a=list(map(int,q.stderr.split()))
    assert a[-1]==q.stdout.count(b'\n')
    (t/'zero.txt').write_bytes(q.stdout)
    print(a,cpu()-t0,flush=True)
    return [a,g.sha(q.stdout)]
if __name__=='__main__':
    if not __debug__:raise ValueError
    st=cpu();t=Path(sys.argv[1]).resolve()
    receipt(D/'zero.json',dict(checked=run(t),cpu=cpu()-st))
