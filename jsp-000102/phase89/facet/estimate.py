"""How many high-prism positions require a low-prism test?"""
from exact import *
def run(k,d):
 t=local.cpu();src=(HERE/'exact.cpp').read_text()
 src=src.replace('res.push_back(-1);','res.push_back(0);')
 src=src.replace('best=min(best,value(h));if(best<=low)break;','int v1=value(h);if(v1<best)for(auto e:v)if(v1<=e.limit)res[e.i]++;')
 src=src.replace('for(auto e:v)res[e.i]=max(best,e.lower);','').encode()
 prep.old.compile(d,src);banks(d)
 v=json.load(gzip.open(HERE/f'dual{k}.json.gz'))['splits']
 F=[[split(w,0),split(w,1)]for w in physical(k)]
 a=json.load(gzip.open(HERE/f'exact{k}-small.json.gz'))['checked']['live']
 inputs=[];labels=[]
 for i,j,b,x,y in a:
    if v[i][0][5]!=26:continue
    if k==8 and v[i][0]==[20,20,20,21,20,26]:continue
    s=int(sum(v[i][0])<130)
    inputs.append([y if s else x,43-(x if s else y),*v[i][s],*F[j][b^s]])
    q=v[i][s^1]
    labels.append((sum(v[i][0][:5]), min(q[:5])+136-2*q[-1]-sum(q[:5])))
 inp='\n'.join(' '.join(map(str,r))for r in inputs).encode()
 res=sp.run([d/'scan',d/'atlas'],input=inp,capture_output=True,check=True)
 count=Counter()
 for key,x in zip(labels,map(int,res.stdout.split()),strict=True):count[key]+=x
 print(count,local.cpu()-t)
 check=dict(source=hash(src),input=hash(inp),output=hash(res.stdout),counts=[list(k)+[n]for k,n in sorted(count.items())],n=list(map(int,res.stdout.split())))
 file=HERE/f'estimate{k}.json.gz'
 if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=local.cpu()-t)).encode(),mtime=0))
 else:assert json.load(gzip.open(file))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d))
