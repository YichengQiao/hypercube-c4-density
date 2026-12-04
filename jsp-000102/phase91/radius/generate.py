"""Fresh native generation for D=59 at threshold 19."""
from rows91 import *
import inspect
sys.path.insert(0,str(M))
import mid
def cpu():
    q=resource.getrusage(-1);return time.process_time()+q.ru_utime+q.ru_stime
def replace(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def inv():
    s=(R/'inverse.cpp').read_text().replace('assert(thirteen || repair.size()<=25);','')
    tag='auto anchor=make_anchors'
    sub=(M/'subset.inc').read_text().replace('17','19').replace('lower_faces>=24','lower_faces>=22 && (k<=6 || (k==7&&lower_faces==26))').replace('T,0,15)<=15','T,0,17)<=17')
    s=replace(s,tag,sub+tag)
    # Choose least possible shore size among pairs of shortest facet words.
    mark='++valid;'
    s=replace(s,mark,'''for(int x:S)for(int y:S)if(x<y&&has_single_bit(unsigned(x^y))&&
                    deg[x]==3&&deg[y]==3&&!(links[x]&(x^y)))return;
                ++valid;''')
    s=replace(s,'int hits=0;bool first=true;V S;','int hits=0;bool first=true;')
    s=replace(s,'int x=y^u;S.push_back(x);hits+=deg[x];','int x=y^u;hits+=deg[x];')
    s=replace(s,'if(!first || hits<low)continue;', '''if(!first || hits<low)continue;
                V S=root;for(int& x:S)x^=u;''')
    s=replace(s,'auto patterns=maps(shore);','''bool direct=(crossing==3||(crossing==5&&k==10))&&s>0&&s<=4&&low>=2*s-1;
        static set<array<int,4>> seen;
        if(direct&&!seen.insert({k,l,s,r}).second)continue;
        auto patterns=maps(direct?V{}:shore);''')
    tag='for(int u=0;u<128;u++) if'
    s=replace(s,tag,(D/'direct.inc').read_text()+'\n'+tag)
    return s.replace('k==7&&lower_faces==26','(k==7&&lower_faces>=26)||(k==8&&lower_faces>=28)')
def rows():
    r=groups(19)
    assert [13,14,32,3,16,0,[0]] in r
    out=[]
    for v,a,b,k,l,s,p in r:
        if (v,a,b,k,l)==(13,14,32,3,16)and s:continue
        if (v,a,b,k,l)==(7,18,34,6,9):continue
        if (v,a,k,l)==(5,26,10,7) or (v==3 and l==8):
            a,b,k,l=b,a,l,k
        out.append([v,a,b,k,l,s,p])
    return out
def compile(t):
    t.mkdir(exist_ok=True,parents=True)
    for exe,src in [('single',(D/'single.cpp').read_text()),('seed',(R/'seed.cpp').read_text().replace('t<=12','t<=16')),
                    ('join',inv()),
                    ('key',(M/'key.cpp').read_text().replace('55>','59>').replace('==55)','==59)'))]:
        f=t/(exe+'.cpp');f.write_text(src)
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',R,f,'-o',t/exe],check=True)
def seeds(t,fresh):
    for d,n in [(28,11),(30,12)]:
        assert not sp.check_output([t/'seed',str(n),str(d)])
    for d,n in banks(rows()):
        f=t/f's{d}_{n}'
        if not fresh and f.exists():continue
        assert not f.is_symlink()
        with f.open('wb')as fp:sp.run([t/'seed',str(n),str(d)],stdout=fp,check=True)
    assert list(map(int,(t/'s18_6').read_bytes().split()))==[1,9,18,19,26,27]
def setup():
    global previous
    previous=mid.generates
    def gen(s,r):
        if s==7:
            assert r==31
            return [tuple(range(7))]
        return previous(s,r)
    mid.generates=gen
    work=rows();mid.groups=lambda _:work
    one=inspect.getsource(mid.one).replace('if v==13','if v==0')
    exec(one.replace('timeout=120','timeout=480'),vars(mid))
def geometry(t,vs,lim):
    st=cpu();setup()
    for v in vs:
        for key in sorted({tuple(r[:4])for r in rows() if r[0]==v}):
            if cpu()-st>lim:print('paused',cpu()-st,flush=True);return
            f=t/('_'.join(map(str,key))+'.gz')
            if f.exists():continue
            print(key,round(cpu()-st,3),flush=True)
            if v==1:
                _,a,b,k=key
                out=sp.check_output([t/'single',str(k),str(b)],input=(t/f's{a}_{k}').read_bytes())
                z=[[r[0],*map(int,r[1:])]for r in (s.split()for s in out.decode().splitlines())]
            else:z=mid.one(t,key)
            f.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
            print(*(r for r in z if r[0]=='total'),flush=True)
base=(OLD/'generate.py').read_text()
exec(base[base.index('def pack('):base.index('def run(t):')])
if __name__=='__main__':
    st=cpu();t=Path(sys.argv[1]);op=sys.argv[2]
    if op=='compile':compile(t)
    elif op=='seeds':seeds(t,'--reuse'not in sys.argv)
    elif op=='geometry':geometry(t,list(map(int,sys.argv[4:])),float(sys.argv[3]))
    elif op=='pack':
        obj=pack(t,rows());f=D/'geometry.gz'
        if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
        else:assert obj==json.load(gzip.open(f))
    else:raise ValueError(op)
    print(round(cpu()-st,4),flush=True)
