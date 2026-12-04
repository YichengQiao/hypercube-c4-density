"""Four nonparallel anchors always cover 172 of 192 edges in row 59."""
from extra import *
def inp(d,prices=None):
 z,book,start=setup(d);F=physical(8)
 gen=json.load(gzip.open(HERE/'exception8.gz'))['checked']
 which=gen['which'];H=defaultdict(list)
 @lru_cache(None)
 def encode(g):return column['pack'](column['physical_edges'](g,[0,1,2,3,4,5]),6)
 for n,line in enumerate(gen['raw'].splitlines()):
    t,c,*g=map(int,line.split());v,j,b,y=which[t]
    w=encode(tuple(g))
    assert tuple(r.bit_count()for r in w)==(21,21,21,21,23,25)
    H[v].append((n,c,F[j]%(1<<64),*w,*split(F[j],b^1)))
 entries={}
 for u,(rs,l,h,opts)in enumerate(z):
    if not H[u]:continue
    j,b,_=rs[0]
    out=[[u,l,h,len(H[u]),*split(F[j],b)],*H[u]]
    for p,W in opts:
       out.append([len(W),20,h,l,*chamber(F[j],p,b,0),*chamber(F[j],p,b,1),link(F[j],p,b)])
       for a,c,x,y in W:
          assert gap(a)+gap(c)==3
          if gap(a)<gap(c):entry=[0,book.index(a),x,y]
          else:entry=[1,book.index(c),y,x]
          if prices is not None:entry[-1]=max(entry[-1],prices.get((u,p,*entry[:2]),0))
          out.append(entry)
       out.append([p])
    entries[u]='\n'.join(' '.join(map(str,r))for r in out)
 return start,entries
def make():
 s=engine().split('struct Sweep')[0].replace('gap<=3;gap++','gap<=1;gap++').replace('out.size()>100000','out.size()>900000')
 return (s+'}\n'+(HERE/'anchors.inc').read_text()).encode()
def hashed():
 s=make().decode()
 m=s.index(' bool search(int d,int anchor,')
 n=s.index('\n};\n}',m)
 s=s[:m]+(HERE/'hashes.inc').read_text()+s[n:]
 s=s.replace('struct Body{',(HERE/'fast.inc').read_text()+'\nstruct Body{')
 s=s.replace('anchors::setup();','anchors::setup();anchors::init();')
 s=s.replace('int id,lo,hi;', 'int id,lo,hi; Cube farWords;')
 s=s.replace('lowfar=load();','for(auto&u:farWords)cin>>u;lowfar=toGraph(farWords);')
 s=s.replace('Q x=toGraph(a);','if(fails(a,farWords,hi))return true;Q x=toGraph(a);')
 return s.encode()
def joined():
 s=hashed().decode()
 s=s.replace('if(rec.a==b){','if(rec.a==b&&rec.c+rec.d<=hi){')
 s=s.replace('if(d==4)return last(a,e,loss);','if(d==4)return last(a,e,loss);if(d==3&&fails(a,farWords,hi))return true;')
 s=s.replace('36000000','360000000').replace('attempts>1000000','attempts>10000000')
 return s.encode()
def main(d,begin,end):
 t=local.cpu();stage='hash'if '--hash'in sys.argv else 'anchor'
 if '--joined'in sys.argv:stage='joined'
 s={'anchor':make,'hash':hashed,'joined':joined}[stage]()
 prep.old.compile(d,s)
 prices={tuple(r[:-1]):r[-1] for r in json.load(gzip.open(HERE/'reprice8.gz'))['checked']['rows']}if stage=='joined'else None
 start,entries=inp(d,prices);start=start.rsplit('0\n',1)[0]
 if stage=='hash':
    previous=json.load(gzip.open(HERE/'anchor8-0-205.gz'))['checked']['rows']
    keys=[r[0]for r in sorted(previous,key=lambda x:x[3])if not r[1]][begin:end]
 elif stage=='joined':
    keys=[r[0] for p in sorted(HERE.glob('hash8-*.gz'))for r in json.load(gzip.open(p))['checked']['rows']if not r[1]][begin:end]
 else:keys=list(entries)[begin:end]
 def msg(keys):return (start+'\n'.join(entries[k]for k in keys)).encode()
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(130,130)if '--record'in sys.argv else(750,750))
 (d/'inp').write_bytes(msg(keys))
 rows=[]
 with (d/'inp').open('rb')as f:
    proc=sp.Popen([d/'scan'],stdin=f,stdout=sp.PIPE,preexec_fn=limit)
    for line in proc.stdout:
        print(line.decode().rstrip(),flush=True)
        rows.append(list(map(int,line.split())))
 rc=proc.wait()
 if rc==-9:
    end=begin+len(rows)
    keys=keys[:len(rows)]
 else:assert not rc
 assert [r[0]for r in rows]==keys
 check=dict(src=hash(s),inp=hash(msg(keys)),rows=rows)
 f=HERE/f'{stage}8-{begin}-{end}.gz';elapsed=local.cpu()-t
 print(len(rows),list(map(sum,zip(*rows))),elapsed)
 if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=elapsed)).encode(),mtime=0))
 else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:main(Path(d),*map(int,sys.argv[1:3]))
