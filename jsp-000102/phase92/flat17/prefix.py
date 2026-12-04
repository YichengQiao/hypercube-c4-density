from sample92 import *
def run(t,record):
    st=cpu();t.mkdir(exist_ok=True)
    if not (t/'u').exists():make(t)
    q=(t/'g.cpp').read_text().replace('17','16').replace('59','52').replace('54','48').replace('118','104')
    q=q.replace('dir[7]==5','dir[7]==4').replace('if(*min_element(dir,dir+8)<5)return;',
        'if(count_if(dir,dir+7,[](int x){return x<4;})>1)return;')
    (t/'pre.cpp').write_text(q)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,t/'pre.cpp','-o',t/'p'],check=True)
    rec=[]
    for n in (6,7,8):
        for a in range(24 if n==8 else 18,31,2):
            m=16-n
            raw=sp.check_output([t/'u',str(m),str(3*m-(48-a)//2)],stderr=sp.DEVNULL)
            file=t/f'p{n}-{a}'
            with file.open('wb')as f:
                r=sp.run([t/'p',str(n),str(a),'0'],input=raw,stdout=f,stderr=sp.PIPE,check=True)
            trace=list(map(int,r.stderr.split()))
            row=[n,a,len(raw.splitlines()),*trace,hashlib.sha256(file.read_bytes()).hexdigest()]
            print(row[:-1],round(cpu()-st,2),flush=True);rec.append(row)
    p=D/'prefix.json'
    if record:p.write_text(json.dumps(dict(checked=rec,cpu=cpu()-st),indent=1)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==rec
if __name__=='__main__':run(Path(sys.argv[1]),'--record'in sys.argv)
