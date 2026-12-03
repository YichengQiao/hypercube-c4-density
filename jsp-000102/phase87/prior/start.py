from rapid import *
def start(t,a=20):
    st=geo.cpu()
    if not(t/'switch').exists():prepare(t)
    prog='g'
    if a==18:
        prog='pos'
        if not(t/'pos').exists():
            from positive import compilepos
            compilepos(t)
    b=sp.check_output([t/'u','10',str(30-(52-a)//2)],stderr=sp.DEVNULL)
    print('seeds',b.count(b'\n'),geo.cpu()-st,flush=True)
    board=t/f'w{a}.txt'
    with board.open('wb')as out:
        p=sp.run([t/prog,'5',str(a),'0'],input=b,stdout=out,stderr=sp.PIPE,check=True)
    data=board.read_bytes()
    trace=list(map(int,p.stderr.split()));assert trace[-1]==data.count(b'\n')
    rec=[b.count(b'\n'),digest(b),trace,digest(data)]
    h=dict(checked=rec,cpu=geo.cpu()-st,rss=resource.getrusage(-1).ru_maxrss)
    print(h,flush=True)
    f=HERE/f'geo{a}.json'
    if '--record'in sys.argv:f.write_text(json.dumps(h,indent=1))
    else:assert rec==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True)
    start(t,18 if '--18'in sys.argv else 20)
