from sample import *
def make(t):
    h=J/'phase84/nine'
    src=(h/'accelerate.py').read_text().split('def enhance(t):')[1].split("    (t/'new.cpp')")[0]
    e=dict(HERE=h,J=J);exec('if True:\n'+src,e);s=e['src']
    s=s.replace("int main(){initcost();",(P/'cost.inc').read_text()+'int main(){initcost();initfine();')
    s=s.replace('if(ok)kept.push_back(m);',(P/'check.inc').read_text()+'if(ok)kept.push_back(m);')
    s=s.replace('int touched[', 'int counted[6]={},multi=0;for(int j=0;j<fs.size();j++)if(pc(fs[j])==4)multi|=1<<j;int touched[')
    s=s[:s.index('  if(!kept.empty())')]+'  for(int z:counted)cout<<z<<" ";cout<<"\\n";}\n}'
    (t/'price.cpp').write_text(s)
    sp.run(['g++','-march=native','-std=c++20','-O3','-I',str(P),str(t/'price.cpp'),'-o',str(t/'price')],check=True)
def run(t):
    st=geo.cpu();make(t)
    x=json.load(gzip.open(P/'sample.gz'));out={}
    for a,(_,_,trace,b)in x.items():
        data=sp.check_output([t/'price'],input=b.encode())
        r=[list(map(int,q.split()))for q in data.splitlines()]
        assert len(r)==trace[-1]
        q=[[sum(k==0 for k in col),sum(col)]for col in zip(*r)]
        out[a]=[len(r),q,hashlib.sha256(data).hexdigest()]
        print(a,len(r),q,geo.cpu()-st,flush=True)
    if '--record'in sys.argv:(P/'price.json').write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st),indent=1))
    elif '--trial'not in sys.argv:assert out==json.loads((P/'price.json').read_bytes())['checked']
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
