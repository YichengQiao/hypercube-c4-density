"""Independent breadth-first spin propagation at the six-deletion, one-unit tier."""
from words import *
def build(t,depth):
    s=(D/'verify.cpp').read_text()
    for u,v in [('i<7','i<6'),('127','63'),('>>7','>>6'),('begin()+7','begin()+6'),
        ('i=7;','i=6;'),('H[0]>1||H[1]>1','H[0]>4||H[1]>4'),
        ('source=1-H','source=4-H'),('22','19'),('p>23','p>20'),
        ('D>=57&&possible.size()<=24','D>=61&&D<=65&&possible.size()<=20'),
        ('max(yes,4)','max(yes,3)'),('room,16','room,'+str(depth))]:
        assert u in s
        s=s.replace(u,v)
    s=s.replace("return field(s,b,room,"+str(depth)+");", """
        vector<int> op;
        for(int i=6;i<15;i++)for(int n:rays[e[i]])if(pc(m[n])==1){
           for(int u:square[n])if(u!=e[i]&&u%8==e[i]%8)op.push_back(u);
        }
        for(int k=-1;k<(room?int(op.size()):0);k++){
            auto t=s;bool good=true;
            for(int j=0;j<int(op.size());j++){
                int &a=t[op[j]],v=1+(j==k);
                if(a && a!=v){good=false;break;}
                a=v;
            }
            if(good&&field(t,b,room,"""+str(depth)+"""))return true;
        }
        return false;""")
    s=s.replace('int e[15]', 'int category; int e[15]')
    s=s.replace('int main(){','int main(int argc,char**argv){category=atoi(argv[1]);')
    s=s.replace('assert(room>=0);', 'if(room!=category)return false;')
    s=s.replace('for(int v=0;v<256;v++){\n                int mn=2',"""
            if(category==1){
                int val[15],due=0;
                for(int i=6;i<15;i++){
                    int nil=0;
                    for(int n:rays[e[i]])if(pc(m[n])==1)for(int f:square[n])
                        if(f!=e[i]&&f%8==e[i]%8)nil+=s[f]==2;
                    val[i]=7+b[i]-nil;due+=nil;
                }
                int charge[15];
                auto bound=[&](int i,int cap){
                    int x=e[i]/8,y=opp[e[i]];
                    int mn=1000,v=1000,w=-1000;
                    for(int z=lo[x];z<=hi[x];z++){
                        int t=val[i]-z;
                        if(t<lo[y]||t>hi[y])continue;
                        int p=q(z+1)+q(t+1);
                        if(p>cap)continue;
                        mn=min(mn,p);v=min(v,z);w=max(w,z);
                    }
                    if(mn<=cap){lo[x]=v;hi[x]=w;lo[y]=val[i]-w;hi[y]=val[i]-v;}
                    return mn;
                };
                for(int i=6;i<15;i++)due+=charge[i]=bound(i,1);
                for(int v=0;v<256;v++)if(!a[v]){
                    if(lo[v]>hi[v])return false;
                    due+=q(clamp(5,lo[v],hi[v]));
                }
                if(due>1)return false;
                if(due==1){
                    for(int i=6;i<15;i++)bound(i,charge[i]);
                    for(int v=0;v<256;v++)if(!a[v]&&lo[v]<=6&&hi[v]>=5){
                        lo[v]=max(lo[v],5);hi[v]=min(hi[v],6);
                    }
                }
            }
            for(int v=0;v<256;v++){
                int mn=2""")
    sp.run(['g++','-x','c++','-O3','-std=c++20','-march=native','-','-o',t/'verify65'],input=s.encode(),check=True)

def replay():
    if not __debug__:raise RuntimeError
    specs=dict(extra='six89other',exceptionCanon='ex65can',twentyCanon='can20',missCanon='cm65')
    checked={}
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t,22)
        for k,src in specs.items():
            p=D/'words'/(k+'.gz')
            if '--pack'in sys.argv:
                raw=(Path(sys.argv[sys.argv.index('--pack')+1])/src).read_bytes()
                p.write_bytes(gzip.compress(raw,mtime=0))
            r=gzip.decompress(p.read_bytes())
            v=sp.run([t/'verify65',str(int(k=='twentyCanon'))],input=r,capture_output=True,check=True)
            rows,choices,splits,remaining=map(int,v.stderr.split())
            assert not v.stdout and not remaining and rows==r.count(b'\n')
            checked[k]=dict(rows=rows,choices=choices,splits=splits,remaining=remaining,sha256=sha(r))
    print(checked)
    f=D/'extra65.json'
    if '--record'in sys.argv:
        a=resource.getrusage(resource.RUSAGE_CHILDREN)
        f.write_text(json.dumps(dict(checked=checked,cpu=a.ru_utime+a.ru_stime,rss=a.ru_maxrss),indent=1)+'\n')
    else:assert checked==json.loads(f.read_text())['checked']
if __name__=='__main__':replay()
