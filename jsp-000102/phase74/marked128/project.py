from words import *
import collections
J=D.parents[1]
def load(p):
 b=p.read_bytes()
 return json.loads(gzip.decompress(b) if p.suffix=='.gz'else b)
def payload():
 qs=[r[1:]for r in load(J/'phase73/near246/screen.json')['checked']['remaining']if r[0]==37]
 assert len(qs)==9
 text=[(J/'phase63/transfer/caps.txt').read_text()]
 def put(data):
    text.append(str(len(data)))
    text.extend(' '.join(map(str,r))for r in data)
 for k in [131,132]:
    items=set()
    for row in load(J/f'phase64/census/atlas{k}.json.gz')['graphs']:
       v=[z.bit_count()for z in row[:6]]
       for i,x in enumerate(v):
           if x>=23:items.add((4294967295^row[i],*v[:i],*v[i+1:]))
    put(sorted(items))
 put(qs);put(load(D/'words.json.gz')['checked']['rows'])
 grouped=collections.Counter()
 for r in load(J/'phase64/census/atlas132.json.gz')['graphs']:
    e=[i.bit_count()for i in r[:6]]
    if 25 not in e:continue
    assert r[6]==46080
    k=e.index(25);del e[k]
    miss=[i for i in range(32) if not r[k]>>i&1]
    for perm in itertools.permutations(range(5)):
       q=tuple(e[i]for i in perm)
       u=[sum((x>>i&1)<<j for j,i in enumerate(perm))for x in miss]
       for t in range(32):
           grouped[sum(1<<(a^t)for a in u),q]+=2
 assert sum(grouped.values())==30720
 put([[h,n,*q,0,0,0,0]for(h,q),n in sorted(grouped.items())])
 return ('\n'.join(text)+'\n').encode()
def run(o):
 t=cpu();dat=payload();old=(J/'phase71/column/quota.cpp').read_text().replace('holes>8','holes>9')
 src='#include<bits/stdc++.h>\n'+old.split(' int n;if(scanf("%d",&n)!=1)return 2;\n for(int ix=')[0].replace('int main()', 'int load()')+' return 0;}\n'+(D/'project.h').read_text()
 with tempfile.TemporaryDirectory()as td:
    exe=Path(td)/'test'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=src.encode(),check=True)
    a=cpu();r=subprocess.check_output([exe,str(o.step),str(int(o.full))],input=dat,timeout=60)
 rows=[]
 for txt in r.splitlines():
    v=list(map(int,txt.split()));assert len(v)==25
    stats=[v[k:k+5]for k in range(5,25,5)]
    assert all(all(n%7680==0 for n in x[1:]) for x in stats)
    rows.append(dict(q=[37]+v[:5],stats=[[s[0]]+[k//7680 for k in s[1:]]for s in stats]))
 ck=dict(rows=rows,step=o.step,full=o.full,sha=hashlib.sha256(dat).hexdigest())
 obj=dict(checked=ck,cpu=cpu()-t,loop=cpu()-a)
 print([r['stats'][3 if o.full else 2]for r in rows],obj['cpu'],obj['loop'])
 file=D/('project'+str(o.step)+('full' if o.full else '')+'.json')
 if o.record:file.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(file.read_text())['checked']==ck
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--step',type=int,default=1);p.add_argument('--full',action='store_true');run(p.parse_args())
