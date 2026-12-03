from pathlib import Path
import subprocess,resource,time,tempfile,hashlib,sys,json,itertools
D=Path(__file__).resolve().parent
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return r.ru_utime+r.ru_stime+time.process_time()
def choices():
 qs=[row for row in json.loads((D.parents[1]/'phase73/near246/screen.json').read_text())['checked']['remaining']if row[0]==37]
 assert len(qs)==9
 targets=set()
 for row in qs:
    for perm in set(itertools.permutations((21,21,21,21,23))):
        targets.add(tuple(sorted(x-y for x,y in zip(row[1:],perm))))
 return sorted(targets)
def source():
 s=(D.parent/'direct/trit.cpp').read_text().replace('103','102')
 s=s.replace('long leaves=','using Quota=array<int,5>;set<Quota>ok;Quota axis;int dir[80];map<Quota,long>wt;long sizeorbits;long leaves=')
 s=s.replace('int id[80]',"""Quota a={};for(int k=0;k<80;k++)a[dir[k]]+=w[k];
 sort(a.begin(),a.end());if(!ok.count(a))return 0;axis=a;
 int id[80]""")
 s=s.replace('return 2*go(go,1ull,0);', 'long t=2*go(go,1ull,0);wt[axis]+=sizeorbits*t;return t;')
 s=s.replace('int y=x+(1<<d);e[x]','dir[slots.size()]=d;int y=x+(1<<d);e[x]')
 s=s.replace('auto last=graphs;', 'sizeorbits=visited.size()-start;auto last=graphs;')
 s=s.replace('U h;while(cin>>h)one(h);','Quota q;while(cin>>q[0]){for(int j=1;j<5;j++)cin>>q[j];assert(cin);ok.insert(q);}')
 return s.replace('assert(visited.size()', 'for(auto [q,n]:wt){for(int i:q)cerr<<i<<" "; cerr<<n<<endl;}assert(visited.size()')
def run():
 t=cpu();qs=choices();src=source()
 with tempfile.TemporaryDirectory()as td:
    exe=Path(td)/'check'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=src.encode(),check=True)
    dat=''.join(' '.join(map(str,r))+'\n' for r in qs).encode()
    r=subprocess.run([exe],input=dat,capture_output=True,timeout=65,check=True)
 rows=[list(map(int,v.split()))for v in r.stdout.splitlines()]
 stat,*byquota=[list(map(int,v.split()))for v in r.stderr.splitlines()]
 assert sum(v[-1] for v in byquota)==sum(n*v for h,n,v in rows)==stat[-1]
 obj=dict(checked=dict(source=hashlib.sha256(src.encode()).hexdigest(),count=stat,quota=byquota,positive=[v for v in rows if v[-1]]),cpu_s=cpu()-t)
 print(stat,byquota,len(obj['checked']['positive']),cpu()-t)
 file=D/'survey.json'
 if '--record'in sys.argv:file.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(file.read_text())['checked']==obj['checked']
if __name__=='__main__':run()
