from far import *
def compile(o,sz):
 src=source().replace('==246','==247').replace('122;', 'amount;').replace('3375360','mass')
 src=src.replace('map<S,vector<G>>tab;','''map<S,vector<G>>tab;
  int amount,mass;inp>>amount>>mass;assert(mass>0&&mass<=STRIDE);
  int n;inp>>n;set<S>need;while(n--){S s;for(int&v:s)inp>>v;need.insert(s);}''')
 src=src.replace('G u[32]={};','''S s;for(int d=0;d<6;d++)s[axes[i][d]]=popcount(raw[d]);
        if(!need.count(s))continue;
        G u[32]={};''')
 src=src.replace('assert(b.size()==mass);','assert(b.size()==mass);b.resize(STRIDE);')
 p=o.work
 cmd=['g++','-DSTRIDE='+str(sz),'-O3','-std=c++20','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',p/'wide']
 if o.ptx:cmd+=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
 subprocess.run(cmd,input=src.encode(),check=True)
 return hashlib.sha256(src.encode()).hexdigest()
def catalog(group,p):
 rows,types,sz=bank(group)
 raw=[str(len(rows))+' '+str(sz),str(len(types))]+[' '.join(map(str,v))for v in types]
 proportions={}
 for s in rows:
    profile=tuple(sorted(i.bit_count()for i in s[:6]))
    if profile not in proportions:
       proportions[profile]=(sum(tuple(sorted(k))==profile for k in types), len(set(permutations(profile))))
    a,b=proportions[profile];assert s[6]*a%b==0
    raw.append(' '.join(map(str,s[:6]+[s[6]*a//b])))
 data=p/'book';data.write_text('\n'.join(raw)+'\n')
 return data,sz
def run(o):
 t=cpu();p=o.work;wall=time.monotonic()
 ref=json.loads((D.parent/'equality/add.json').read_text())['checked']
 assert seal(o.source)==ref['files']['exact'][1]
 subprocess.run(['g++','-O3','-std=c++20',D/'sort.cpp','-o',p/'sort'],check=True)
 with o.source.open('rb')as f:ordered=subprocess.check_output([p/'sort'],stdin=f).splitlines(True)
 allq=charts();sh=compile(o,12039744);jobs=defaultdict(list)
 for i,r in enumerate(ordered):
    q=list(map(int,r.split()[-6:]))
    ix=10 if three(q) else allq.index(q)
    jobs[ix].append((i,r))
 for ix in sorted(jobs):
    if ix not in o.ids:continue
    v=jobs[ix]
    qs=[q for q in allq if three(q)]if ix==10 else [allq[ix]]
    assert len(v)==sum(r[10]for r in ref['rows']if r[:5]+[37]in qs)
    b=cpu();c=time.monotonic()
    data,sz=catalog(qs,p)
    inp=b''.join(r for i,r in v)
    if ix==8:
        cpp=(D/'merge.cpp').read_text().split('int main(int ac')[0]+(D/'last.h').read_text()
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-I'+str(D),'-o',p/'last'],check=True,input=cpp.encode())
        inp=subprocess.check_output([p/'last','10'],input=inp,timeout=35)
        (p/'end').write_bytes(inp)
        v=list(enumerate(inp.splitlines(True)))
    ans=subprocess.check_output([p/'wide',data,'48',o.ptx or 'cpu'],input=inp,timeout=o.cap+wall-time.monotonic())
    reports=[list(map(int,s.split()))for s in ans.splitlines()]
    assert len(reports)==len(v) and all(a[0]==i for i,a in enumerate(reports))
    bad=[[v[i][0],n]for i,j,k,n in reports if n]
    ck=dict(size=len(v),mass=sz,bank=seal(data),sums=list(map(sum,zip(*reports)))[1:],
          input=hashlib.sha256(inp).hexdigest(),missing=bad,sha=hashlib.sha256(ans).hexdigest())
    obj=dict(checked=ck,source=sh,cpu=cpu()-b,wall=time.monotonic()-c,rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    file=D/('left%d.json'%ix)
    if o.record:file.write_text(json.dumps(obj,indent=2)+'\n')
    else:assert json.loads(file.read_text())['checked']==ck
    print(ix,len(v),ck['sums'],cpu()-t,flush=True)
if __name__=='__main__':
 x=argparse.ArgumentParser();x.add_argument('work',type=Path);x.add_argument('source',type=Path)
 x.add_argument('--record',action='store_true');x.add_argument('--ptx',type=Path)
 x.add_argument('--ids',type=int,nargs='+',default=[0,3,5,6,8,10]);x.add_argument('--cap',type=int,default=490)
 x.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
 run(x.parse_args())
