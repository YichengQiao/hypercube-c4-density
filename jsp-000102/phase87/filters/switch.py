from test import *
def mk(t):
    make(t)
    s=(t/'price.cpp').read_text()
    a,b=s.index('int main()'),s.index('int f[16384]')
    s=s[:a]+"""struct Role {int mask,cand,priv,solo;};
struct State {
 Shape s;int counted[6]={},at[256]={},ray[15]={},moved[15],single[15]={};
 unsigned char fid[16384]={};
 vector<Role> kept;
 State(Shape s):s(s){
 """+s[b:]
    s=s.replace("vector<int> kept,stars0;", "vector<int> stars0;").replace("    int at[256]={};","")
    s=s.replace("int counted[6]={},multi=0;","int multi=0;").replace('int ray[15]={},odd=0;','int odd=0;')
    s=s.replace('for(int v:f)if(pc(v)>=2)fs.push_back(v);',
    'for(int j=0;j<16384;j++) if(pc(f[j])>=2){fs.push_back(f[j]);fid[j]=fs.size();}')
    s=s.replace('if(n>=2)',"""for(int f0:squares[s[i]])if(pc(f[f0])==1)
       single[i]|=1<<((f0/2048)^(f0/256%8)^(s[i]%8));
    if(n>=2)""")
    s=s[:s.index('if(ok)kept.push_back(m);')]+'kept.push_back({m,candidate,sing[m],solo});}}};\n'
    (t/'switch.cpp').write_text(s+(P/'switch.inc').read_text())
    sp.run(['g++','-march=native','-std=c++20','-O3','-I',str(P),str(t/'switch.cpp'),'-o',str(t/'switch')],check=True)
def run(t):
    st=geo.cpu();mk(t);out={}
    x=json.load(gzip.open(P/'sample.gz'))
    for a,(_,_,trace,b)in x.items():
        data=sp.check_output([t/'switch'],input=b.encode())
        r=[list(map(int,q.split()))for q in data.splitlines()]
        assert len(r)==trace[-1]
        q=[[sum(k==0 for k in col),sum(col)]for col in zip(*r)]
        out[a]=[len(r),q,hashlib.sha256(data).hexdigest()]
        print(a,len(r),q,geo.cpu()-st,flush=True)
    if '--record'in sys.argv:(P/'switch.json').write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st),indent=1))
    elif '--trial'not in sys.argv:assert out==json.loads((P/'switch.json').read_bytes())['checked']
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
