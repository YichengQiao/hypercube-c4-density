"""Use every other eligible reading of the remaining low prisms."""
from bound import *
import runpy
data=runpy.run_path(str(HERE/'summary.py'))['data']
def info(k,d):
 assert k in (8,9)
 B,rows=choices(k,d,True)
 live=data(k,k==8)[1];F=physical(k)
 lows={u:y for u,x,y,n in live.values()}
 cards=json.loads((ROOT/'phase63/nextfaces/high-five.json').read_text())
 cards=[[w>>(i*16)&65535 for i in range(5)]for n,w,_ in cards if n==55]
 entries=[[len(B)],*B,[len(cards)],*cards]
 keys=[]
 for u,row in enumerate(rows):
    if u not in lows:continue
    _,j,b,*_=row['members'][0]
    for cost,p,pairs in row['choices'][1:]:
       assert all(11<=B[i][4]<=14 for a,c,*_ in pairs for i in [a,c])
       entries.append([len(keys),len(pairs),row['q'][p],row['lim'],row['low'],
            *chamber(F[j],p,b,0),*chamber(F[j],p,b,1),link(F[j],p,b)])
       keys.append((u,p))
       entries.extend(pairs)
 return live,keys,'\n'.join(' '.join(map(str,r))for r in entries).encode()
def run(k,d):
 t=local.cpu();s=source();prep.old.compile(d,s)
 live,keys,inp=info(k,d)
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(170,170))
 res=sp.run([d/'scan'],input=inp,capture_output=True,preexec_fn=limit,check=True)
 records=[];maxi=defaultdict(int)
 for (u,p),line in zip(keys,res.stdout.splitlines(),strict=True):
    j,r,x,y=map(int,line.split())
    assert j==len(records)
    records.append([u,p,r,x,y])
    maxi[u]=max(maxi[u],r)
 keep=[[i,j,b,h,x,max(y,maxi[h])]for (i,j,b),(h,x,y,n)in live.items() if x+max(y,maxi[h])<=43]
 check=dict(src=hash(s),inp=hash(inp),rows=records,live=keep)
 f=HERE/f'repeat{k}.gz';elapsed=local.cpu()-t
 print(len(records),len(keep),len(set(r[3]for r in keep)),elapsed)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=elapsed)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(8 if '--eight'in sys.argv else 9,Path(d))
