from probe import *
def work(t,a):
    st=geo.cpu()
    m,k,b=seed(t,a);f=t/f'w{a}.txt'
    with f.open('wb')as y:
        p=sp.run([t/'pair',str(m),str(k)],input=b,stdout=y,stderr=sp.PIPE,check=True)
    trace=list(map(int,p.stderr.split()));z=f.read_bytes()
    assert z.count(b'\n')==trace[-1]
    data=dict(checked=[b.count(b'\n'),digest(b),trace,digest(z)],cpu=geo.cpu()-st,rss=resource.getrusage(-1).ru_maxrss)
    h=ROOT/f'geo{a}.json'
    if '--record'in sys.argv:h.write_text(json.dumps(data,indent=1))
    else:assert json.loads(h.read_bytes())['checked']==data['checked']
    print(a,trace,data['cpu'],flush=True)
def generate(t):
    if not(t/'pair').exists():prepare(t);prep(t)
    for a in range(18,35,2):work(t,a)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True);generate(t)
