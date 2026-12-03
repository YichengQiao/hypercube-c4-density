from words import *
def script():
 s=source().replace('long color(', (D/'cores.h').read_text()+'\nlong color(')
 s=s.replace('axis=a;', 'axis=a;if(!representative(w))return 0;')
 s=s.replace('if(first<0)return 1l<<(slots-popcount(seen));', 'if(first<0){finish(w,id,rename,slots,seen,plus);return 1l<<(slots-popcount(seen));}')
 s=s.replace('unordered_set<U>visited','setup(slots);unordered_set<U>visited').replace('long start=visited.size();','stab.clear();long start=visited.size();')
 s=s.replace('visited.insert(k);','visited.insert(k);if(k==h)remember(h,p,t);')
 s=s.replace('sizeorbits=visited.size()-start;', 'sizeorbits=visited.size()-start;assert(sizeorbits*stab.size()==3840);for(int i=0;i<80;i++)assert(stab[0].img[i]==i);')
 a=s.index('     cout<<h');b=s.index(' };',a);s=s[:a]+s[b:]
 s=s[:s.index(' cerr<<visited.size()')] + """
 assert(visited.size()==906192);
 for(auto [k,v]:tally){for(int i:k)cerr<<i<<" ";for(auto j:v)cerr<<j<<" ";cerr<<endl;}
}
"""
 return s
def seal(f):
 with f.open('rb')as h:return hashlib.file_digest(h,'sha256').hexdigest()
def run(o):
 t=cpu();src=script()
 ref=json.loads((D/'survey.json').read_text())['checked']['quota']
 idx=o.ids or list(range(len(ref)))
 qs=[ref[k][:5]for k in idx] if o.ids else choices()
 tag=''.join(map(str,o.ids)) if o.ids else 'full'
 exe=o.work/'cores';out=o.work/tag
 if not exe.exists() or o.force:
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=src.encode(),check=True)
 dat=''.join(' '.join(map(str,r))+'\n'for r in qs).encode()
 with out.open('wb') as f:r=subprocess.run([exe],input=dat,stdout=f,stderr=subprocess.PIPE,timeout=o.cap)
 if r.returncode: print(r.stderr);r.check_returncode()
 rows=[list(map(int,v.split()))for v in r.stderr.splitlines()]
 assert [row[:5]+[row[6]+row[8]]for row in rows]==[ref[j]for j in idx]
 ck=dict(rows=rows,source=hashlib.sha256(src.encode()).hexdigest(),stream=seal(out))
 size=sum(r[7]for r in rows);assert out.stat().st_size==size*28
 obj=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 print(rows,size,cpu()-t)
 file=D/('cores'+tag+'.json')
 if o.record:file.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(file.read_text())['checked']==ck
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('work',type=Path)
 p.add_argument('--ids',type=int,nargs='+');p.add_argument('--record',action='store_true');p.add_argument('--force',action='store_true')
 p.add_argument('--cap',type=int,default=135);run(p.parse_args())
