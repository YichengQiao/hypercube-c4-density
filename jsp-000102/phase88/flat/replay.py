"""Minimum incidence seven, distance fifteen, 57 even squares."""
import argparse,gzip,json,resource,itertools,sys,subprocess as sp,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(0,str(J/'phase87/prior'))
import roll
cpu=roll.geo.cpu
sha=roll.digest
def build(t):
    roll.prepare(t)
    import fast
    fast.build(t)
    compilegeo(t)
def sources():
    s=(J/'phase81/five/gauge.cpp').read_text().replace('53','57').replace('106','114')
    s=s[:s.index('int main()')]+'long N=0,G=0;unordered_set<string> signatures;\nvoid inspect(int(&w)[15]){\n'+s[s.index('  int st['):]
    s=s[:s.index(' cerr<<N')]
    s=s.replace('second)continue;', 'second)return;').replace('if(!rec(rec,0,0,0))continue;', 'if(!rec(rec,0,0,0))return;')
    s=s.replace('assert(faces.size()==57);','''assert(faces.size()==57 && dir[7]==7);
    for(int e:w)if(hit[e]==7)return;
    if(*min_element(dir,dir+8)<7)return;
    for(int i=0;i<8;i++)if(dir[i]<15){
        int n[2]={};for(int e:w)if(e%8!=i)n[e/8>>i&1]++;
        if(2*min(n[0],n[1])+dir[i]<15)return;
    }''')
    s+=(J/'phase84/flat/extend.cpp').read_text()
    s=s.replace('long N=0','int weight=-1;long N=0')
    s=s.replace('geometry();int','if(argc>=5)weight=atoi(argv[2]);geometry();int')
    s=s.replace('if(2*min(n[0],n[1])+dir[i]<15)return;', '''if(2*min(n[0],n[1])+dir[i]<15)return;
        if(weight>=0&&dir[i]==7){
            int j=n[0]>n[1];
            int a=j?side[i]:50-side[i];
            if(n[j]==4 || min(side[i],50-side[i])<=16)return;
            if(n[j]==5&&n[1-j]==10&&a<weight)return;
            if(n[j]==5){
                for(int e:w)if(e%8!=i&&((e/8>>i)&1)==j &&
                   (pc(st[e/8]&~(1<<i))>=4 || pc(st[endv(e)]&~(1<<i))>=4))return;
            }
        }''')
    physical=(J/'phase87/prior/physical.cpp').read_text().replace('==52','==50').replace('D[7]==5','D[7]==7').replace('D+8)==5','D+8)==7').replace('if(a!=20||m!=5)','')
    six=s[:s.index('// Count all unordered')]+(P/'extra.cpp').read_text()
    six=six.replace('n[j]==5&&n[1-j]==10&&a<weight','n[j]==5&&n[1-j]==10')
    six=six.replace('if(n[j]==5){', '''if(n[j]==6&&n[1-j]==9&&a<weight)return;
            if(n[j]==5){''')
    six=six.replace('++G;', '''for(int x:sites)if(x<128&&pc(st[x])==4&&pc(st[x+128])==3)return;
    ++G;''')
    seven=six[:six.index('using V=uint64_t;')]+(P/'anchor.cpp').read_text()
    seven=seven.replace('n[j]==6&&n[1-j]==9&&a<weight', '(n[j]==6&&n[1-j]==9)||(n[j]==7&&n[1-j]==8&&a<weight)')
    return dict(geo=s,physical=physical,six=six,seven=seven)
def compilegeo(t):
    for name,src in sources().items():
        sp.run(['g++','-std=c++20','-O3','-march=native','-I',str(P),'-x','c++','-','-o',str(t/name)],input=src.encode(),check=True)
def work(t,m,a,period,record,onlygeo=False):
    st=cpu()
    r=15-m
    seeds=sp.check_output([t/'u',str(r),str(3*r-(50-a)//2)],stderr=sp.DEVNULL)
    other=[]
    if m==7:
        n=m
        u=sp.check_output([t/'u',str(m),str(3*m-a//2)],stderr=sp.DEVNULL) if seeds else b''
        if len(u)>len(seeds):u,seeds,n=seeds,u,r
        bank=t/f'pair{a}';bank.write_bytes(u)
        other=[n,u.count(b'\n'),sha(u)]
    total=seeds.count(b'\n')
    if period>1:seeds=b''.join(itertools.islice(seeds.splitlines(True),0,None,period))
    key=f'm{m}a{a}p{period}'
    print(key,'seeds',total,seeds.count(b'\n'),cpu()-st,flush=True)
    f=t/key
    with f.open('wb')as fp:
        flags=['transfer'] if m==5 and period==1 else []
        gen='six' if m==6 else 'geo'
        cmd=[t/gen,str(m),str(a),'0',*flags] if m<7 else [t/'seven','7',str(a),str(n),bank]
        trace=list(map(int,sp.run(cmd,input=seeds,stdout=fp,stderr=sp.PIPE,check=True).stderr.split()))
    print(key,'trace',trace,cpu()-st,flush=True)
    with f.open('rb')as fp:
        phys=list(map(int,sp.check_output([t/'physical',str(m),str(a)],stdin=fp).split()))
    assert phys[0]==phys[1]==trace[-1]
    seed=[total,seeds.count(b'\n'),sha(seeds),*other]
    base=[seed,trace,phys,sha(f.read_bytes())]
    if onlygeo:print(base,flush=True);return
    worker=t/'dense';worker.mkdir(exist_ok=True)
    for name,src in [('switch','fast'),('field','field')]:
        if not (worker/name).exists():(worker/name).symlink_to(t/src)
    before=cpu();parts=[];tail=[]
    with f.open('rb')as fp:
        for k in range(0,trace[-1],roll.B):
            rows=list(itertools.islice(fp,roll.B))
            assert len(rows)==min(trace[-1]-k,roll.B)
            part=roll.body(worker,rows,k)
            parts.append(part);tail.extend(row for row in part[-1]if row[-1])
            if not k%(roll.B*6):print(k,len(tail),cpu()-before,flush=True)
    receipt=dict(checked=[base,parts,tail],geo_cpu_s=before-st,worker_cpu_s=cpu()-before,
                 rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    loc=P/(key+'.gz')
    if record:loc.write_bytes(gzip.compress(json.dumps(receipt).encode(),mtime=0))
    else:assert json.load(gzip.open(loc))['checked']==receipt['checked']
    print(key,'tail',len(tail),'CPU',cpu()-st,flush=True)
if __name__=='__main__':
    if not __debug__:raise ValueError()
    a=argparse.ArgumentParser()
    a.add_argument('--dir',type=Path);a.add_argument('--reuse',action='store_true')
    a.add_argument('--record',action='store_true');a.add_argument('--geo',action='store_true')
    a.add_argument('--m',type=int,default=4,choices=[4,5,6,7])
    a.add_argument('--period',type=int,default=1)
    a.add_argument('a',nargs='*',type=int)
    o=a.parse_args()
    with tempfile.TemporaryDirectory()as td:
        t=(o.dir or Path(td)).resolve();t.mkdir(exist_ok=True)
        if not o.reuse:
            tic=cpu();build(t);print('build',cpu()-tic,flush=True)
        for val in o.a:work(t,o.m,val,o.period,o.record,o.geo)
