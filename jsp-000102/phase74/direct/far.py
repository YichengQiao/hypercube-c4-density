from bank import *
import sys
sys.path.insert(0,str(J/'phase73/odd58'))
from alternate import source
def build(o,mass,amount):
 src=source().replace('==246','==247').replace('122;',str(amount)+';').replace('3375360',str(mass))
 src=src.replace('map<S,vector<G>>tab;','''map<S,vector<G>>tab;
  int n;inp>>n;set<S>need;while(n--){S s;for(int&v:s)inp>>v;need.insert(s);}''')
 src=src.replace('G u[32]={};','''S s;for(int d=0;d<6;d++)s[axes[i][d]]=popcount(raw[d]);
        if(!need.count(s))continue;
        G u[32]={};''')
 if mass<4028288: src=src.replace('assert(b.size()=='+str(mass)+');','assert(b.size()=='+str(mass)+');b.resize(4028288);')
 p=o.work
 cmd=['g++','-O3','-std=c++20','-march=native','-I'+str(J/'phase72/bulk'),'-x','c++','-','-o',p/'other']
 if o.ptx:cmd+=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
 subprocess.run(cmd,input=src.encode(),check=True)
 return hashlib.sha256(src.encode()).hexdigest()
def run(o):
 t=cpu();p=o.work;wall=time.monotonic()
 if o.join3:
    parent=json.loads((D.parent/'near129/join3.json').read_text())['checked']
    assert seal(o.join3)==parent['sha']
    inp=p/'q129'
    subprocess.run(['g++','-O3','-std=c++20',D/'sort.cpp','-o',p/'sort'],check=True)
    with o.join3.open('rb')as f,inp.open('wb')as dst:subprocess.run([p/'sort'],stdin=f,stdout=dst,check=True)
    quotas=sorted({tuple(map(int,r.split()[-6:]))for r in inp.read_bytes().splitlines()})
    ref=dict(rows=parent['stats'][8],stream=seal(inp))
 else:
    inp=p/'three'
    quotas=[q for q in charts()if three(q)]
    ref=json.loads((D/'export.json').read_text())['checked']
 rows,types,sz=bank(quotas)
 assert sz==(3995840 if o.join3 else 4028288)
 raw=[str(len(types))]+[' '.join(map(str,v))for v in types]
 for s in rows:
    profile=tuple(sorted(i.bit_count()for i in s[:6]))
    a=sum(tuple(sorted(k))==profile for k in types)
    b=len(set(permutations(profile)));assert s[6]*a%b==0
    raw.append(' '.join(map(str,s[:6]+[s[6]*a//b])))
 data=p/'bank';data.write_text('\n'.join(raw)+'\n')
 sh=build(o,sz,len(rows));assert seal(inp)==ref['stream']
 with inp.open('rb')as f:r=subprocess.check_output([p/'other',data,'75',o.ptx or 'cpu'],stdin=f,timeout=o.timeout)
 v=[list(map(int,z.split()))for z in r.splitlines()]
 assert len(v)==ref['rows'] and all(a[0]==i for i,a in enumerate(v))
 bad=[(i,k)for i,_,_,k in v if k]
 ck=dict(bank=seal(data),source=sh,input=seal(inp),rows=len(v),sums=list(map(sum,zip(*v)))[1:],missing=bad,sha=hashlib.sha256(r).hexdigest())
 obj=dict(checked=ck,cpu_s=cpu()-t,wall=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,ptx=seal(o.ptx) if o.ptx else None)
 print(str(obj)[:600])
 fn=D/('far129.json'if o.join3 else 'far.json')
 if o.record:fn.write_text(json.dumps(obj,indent=2)+'\n')
 else: assert json.loads(fn.read_text())['checked']==ck
if __name__=='__main__':
 x=argparse.ArgumentParser();x.add_argument('work',type=Path);x.add_argument('--record',action='store_true')
 x.add_argument('--join3',type=Path)
 x.add_argument('--ptx',type=Path);x.add_argument('--timeout',type=int,default=80)
 x.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
 run(x.parse_args())
