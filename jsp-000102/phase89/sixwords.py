"""Independent breadth-first spin propagation at the six-deletion, zero-price tier."""
from words import *
def build(t,depth):
    s=(D/'verify.cpp').read_text()
    for u,v in [('i<7','i<6'),('127','63'),('>>7','>>6'),('begin()+7','begin()+6'),
        ('i=7;','i=6;'),('H[0]>1||H[1]>1','H[0]>4||H[1]>4'),
        ('source=1-H','source=4-H'),('22','19'),('p>23','p>20'),
        ('D>=57&&possible.size()<=24','D==67&&possible.size()<=19'),
        ('room,16','room,'+str(depth))]:
        assert u in s
        s=s.replace(u,v)
    s=s.replace('return field(s,b,room,',"""for(int i=6;i<15;i++)for(int n:rays[e[i]])if(pc(m[n])==1){
           for(int u:square[n])if(u!=e[i]&&u%8==e[i]%8){
              if(s[u]>1)return false;s[u]=1;
           }
        }
        return field(s,b,room,""")
    sp.run(['g++','-x','c++','-O3','-std=c++20','-march=native','-','-o',t/'verify6'],input=s.encode(),check=True)
def replay():
    if not __debug__:raise RuntimeError
    p=D/'words/six.gz'
    if '--pack'in sys.argv:
        p.write_bytes(gzip.compress(Path(sys.argv[sys.argv.index('--pack')+1]).read_bytes(),mtime=0))
    r=gzip.decompress(p.read_bytes())
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);build(t,20)
        v=sp.run([t/'verify6'],input=r,capture_output=True,check=True)
        rows,choices,splits,remaining=map(int,v.stderr.split())
        assert not v.stdout and not remaining and rows==choices==r.count(b'\n')
        ans=dict(rows=rows,choices=choices,splits=splits,remaining=remaining,sha256=sha(r))
        print(ans)
        f=D/'sixwords.json'
        if '--record'in sys.argv:
            a=resource.getrusage(resource.RUSAGE_CHILDREN)
            f.write_text(json.dumps(dict(checked=ans,cpu=a.ru_utime+a.ru_stime,rss=a.ru_maxrss),indent=1)+'\n')
        else:assert ans==json.loads(f.read_text())['checked']
if __name__=='__main__':replay()
