from rapid import *
def run(t,m,aa):
    st=geo.cpu()
    sp.run(['g++','-march=native','-std=c++20','-O3',HERE/'physical.cpp','-o',t/'phy'],check=True)
    ds=HERE if m==5 else HERE/'pair'
    out={}
    for a in aa:
        f=t/f'w{a}.txt'
        h=json.loads((ds/f'geo{a}.json').read_bytes())['checked']
        assert digest(f.read_bytes())==h[-1]
        with f.open('rb')as z:x=sp.check_output([t/'phy',str(m),str(a)],stdin=z)
        d=list(map(int,x.split()));assert d[0]==h[2][-1]
        out[str(a)]=d
    print('physical',m,out,geo.cpu()-st,flush=True)
    f=ds/'physical.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st),indent=1))
    else:assert out==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    m=int(sys.argv[2]);assert m in(5,7)
    run(Path(sys.argv[1]),m,(18,20)if m==5 else range(18,35,2))
