from sample92 import *
def go(t,record):
    st=cpu();t.mkdir(exist_ok=True)
    if not (t/'u').exists():make(t)
    s=(t/'g.cpp').read_text().replace('  ++G;','  for(int e:w)if(hit[e]==7)return; ++G;')
    s=s.replace('if(j==final){inspect(w);return;}',"""if(j==6){
          for(int u=0;u<m;u++)if(find(w+m,w+m+6,seed[u])==w+m+6){
             bool good=false;
             for(int f:squares[seed[u]])if(f/256%8!=7 && !fixed[f])good=true;
             if(!good)return;
          }
        }
        if(j>=6 && delta+5*(final-j)<need)return;
        if(j==final){
            for(int u=m+6;u<17;u++){
               bool good=false;
               for(int f:squares[w[u]])if(f/256%8!=7 && !parity[f])good=true;
               if(!good)return;
            }
            inspect(w);return;}""")
    s=s.replace('auto rec=[&](auto&&self,int j,int pos','bool fixed[16384]={};for(int e:seed)for(int f:squares[e])fixed[f]^=true;\n    auto rec=[&](auto&&self,int j,int pos')
    (t/'pos.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,t/'pos.cpp','-o',t/'pos'],check=True)
    out=[]
    for n,a,K in [(6,22,1000),(7,22,1000)]+[(n,a,k)for n,k in [(6,600),(7,200),(8,60)]for a in (24,26,28,30,32)]:
        ss=cpu();m=17-n
        raw=sp.check_output([t/'u',str(m),str(3*m-(54-a)//2)],stderr=sp.DEVNULL).splitlines(True)
        k=min(len(raw),K)
        if not k:continue
        data=b''.join(raw[len(raw)*(2*i+1)//(2*k)]for i in range(k))
        f=t/f's{n}-{a}'
        with f.open('wb')as y:r=sp.run([t/'pos',str(n),str(a),'0'],input=data,stdout=y,stderr=sp.PIPE,check=True)
        trace=list(map(int,r.stderr.split()));z=f.read_bytes();assert z.count(b'\n')==trace[-1]
        row=[n,a,len(raw),k,*trace,hashlib.sha256(z).hexdigest()]
        out.append(row)
        print(row[:-1],round(trace[-1]*len(raw)/k),cpu()-ss,flush=True)
    obj=dict(checked=out,cpu=cpu()-st);p=D/'positive.json'
    if record:p.write_text(json.dumps(obj,indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==out
if __name__=='__main__':
    assert __debug__
    go(Path(sys.argv[1]),'--record'in sys.argv)
