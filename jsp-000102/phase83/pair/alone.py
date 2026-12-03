"""Global isolated edits at 55 defects, distance 15."""
from geo import *
B=D.parents[1]/'phase80'
sys.path.insert(0,str(B/'connected'))
import field
def cc(t,name,s):
    (t/(name+'.cpp')).write_text(s)
    g.cc(t/(name+'.cpp'),t/name)
def replace(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def make(t):
    cc(t,'sel','#include "../../phase80/broad/geometry.hpp"\nint N=14;int pc(int x){return popcount(unsigned(x));}\n'+
       (B/'broad/main.cpp').read_text().split('int main(')[0]+"""int main(){
       geometry();array<int,15>w{};
       while(cin>>w[0]){
           for(int i=1;i<14;i++)cin>>w[i];
           int d=0;bool q[16384]={};
           for(int i=0;i<14;i++)for(int f:squares[w[i]])d+=2*(q[f]^=1)-1;
           if(d!=48||shortcut(w))continue;
           for(int i=0;i<14;i++)cout<<w[i]<<" ";cout<<"\\n";
       }}""")
    s=(B/'connected/mark.cpp').read_text().replace('15','14').replace('1+3*r','2+3*r').replace('r>7','r>6')
    cc(t,'m14',s)
    s=field.src
    for a,b in [('int,15>','int,14>'),('<15;','<14;'),('defects==53','defects==48'),
            ('size()-1-3*r','size()-2-3*r'),('zmo<1','zmo<2'),('qG>=zmo','qG+1>=zmo'),
            ('u=lowq(lo+a,hi+a),g=lowq(lo+a-b,hi+a-b)','u=(a+b?lowq(lo+a,hi+a):0),g=(a+b?lowq(lo+a-b,hi+a-b):0)'),
            ('qU+opp-u+lowq(d+a,d+a)>left','(a+b&&qU+opp-u+lowq(d+a,d+a)>left)'),
            ('qG-g+lowq(d+a-b,d+a-b)>=zmo','(a+b&&qG+1-g+lowq(d+a-b,d+a-b)>=zmo)'),
            ('pc(danger)<=gain','pc(danger)+t<=gain'),
            ('if(qU+opp>left', '''int h0=qH[0],h1=qH[1];
            for(int x=0;x<256;x++)if(!plus[x]&&!minus[x]) (pc(x)%2?h1:h0)-=row[x][4];
            if(min(h0,h1)>K-3||h0+h1>2*K-4)return false;
            if(qU+opp>left''')]:
        s=replace(s,a,b)
    cc(t,'fld14',s)
def run(t):
    st=cpu();make(t)
    raw=(t/'bank').read_bytes()
    W=sp.check_output([t/'sel'],input=raw)
    print(len(W.splitlines()),cpu()-st,flush=True)
    (t/'w14').write_bytes(W)
    p=sp.run([t/'m14'],input=W,check=True,capture_output=True)
    n,N=map(int,p.stderr.split());assert n==W.count(b'\n')
    print(n,N,cpu()-st,flush=True)
    b=p.stdout
    info=[g.sha(raw),g.sha(W),n,N,g.sha(b)]
    for d in (0,10,22):
        out=sp.check_output([t/'fld14','1',str(d)],input=b)
        new=[];m=nodes=0
        for l,o in zip(b.splitlines(),out.splitlines(),strict=True):
            v=l.split();r=o.split();assert v[:2]==r[:2]
            nodes+=int(r[2]);a=r[3:];m+=len(a)
            if a:
                assert set(a)<=set(v[16:])
                new.append(b' '.join([v[0],str(len(a)).encode(),*v[2:16],*a])+b'\n')
        b=b''.join(new); (t/f'a{d}').write_bytes(b)
        info.append([d,g.sha(out),len(new),m,nodes])
        print(d,m,len(new),nodes,cpu()-st,flush=True)
        if not b:break
    return info
def receipt(f,rep):
    if '--record'in sys.argv:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert rep['checked']==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True,parents=True)
    start=cpu()
    if '--bank'not in sys.argv:
        g.cc(B/'broad/peel.cpp',t/'peel')
        with (t/'bank').open('wb')as fh:sp.run([t/'peel','14','25'],stdout=fh,check=True)
    t0=cpu()
    receipt(D/'alone.json',dict(checked=run(t),peel=t0-start,solve=cpu()-t0))
