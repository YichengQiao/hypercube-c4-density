from setup import *
import itertools,gzip
def make(t):
    s=(U/'project.py').read_text().split('def run(t):',1)[1].split('    src=')[0]
    s=edit(edit(edit(s,"'57'","'59'"),"'114'","'118'"),"'100);'","'104);'")
    s=edit(s,"'257'","'259'")
    exec('def go(t):'+s+'\ngo(t)',dict(globals(),t=t))
def process(t,v,k):
    f=sp.run([t/'project'],input=b''.join(v),capture_output=True,check=True)
    a=list(map(int,f.stderr.split()));assert a[-1]==f.stdout.count(b'\n')
    w=f.stdout.splitlines(True)
    ret=[]
    for i in range(0,len(w),16384):
        ret.append(roll.body(t,w[i:i+16384],i))
    return [k,len(v),a,sha(f.stdout),ret]
def run(t,start,limit=0):
    st=cpu();counts,d,_=json.loads((D/'groups.json').read_bytes())['checked'];n=counts[-2]
    assert sha((t/'grp.txt').read_bytes())==d
    stop=min(n,start+limit)if limit else n
    parts=[]
    with (t/'grp.txt').open('rb')as f:
        for _ in range(start):next(f)
        for k in range(start,stop,8192):
            w=list(itertools.islice(f,min(8192,stop-k)))
            q=process(t,w,k);parts.append(q)
            if (k-start)%32768==0:print(k,q[2],cpu()-st,flush=True)
    obj=dict(checked=parts,cpu=cpu()-st,peak_kib=resource.getrusage(-1).ru_maxrss)
    p=D/f'touch{start}-{stop}.gz'
    if '--record'in sys.argv:p.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
    else:assert json.load(gzip.open(p))['checked']==parts
    print(sum(v[2][-1]for v in parts),obj['cpu'],sum(len(w[-1])for p in parts for v in p[-1]for w in v[-1]))
if __name__=='__main__':
    t=Path(sys.argv[1])
    if sys.argv[2]=='make':make(t)
    else:run(t,*map(int,sys.argv[2:4]))
