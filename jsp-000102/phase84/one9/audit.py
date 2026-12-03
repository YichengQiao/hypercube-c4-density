from solve import *
def verifier(t):
    env=dict(globals());s=(V/'independent.py').read_text()
    src="def make(t):\n"+s[s.index("    key="):s.index("def test(")]
    env["A"]=J/'phase83/arms'
    def cc(t,k,s):
        (t/(k+'.cpp')).write_text(s)
        g.cc(t/(k+'.cpp'),t/k)
    env["cc"]=cc
    exec(src.replace("card(w,7)","card(w,9)"),env)
    env['make'](t)
    g.cc(D/'brute.cpp',t/'brute')
def sample(raw):
    p=set()
    for r in raw.splitlines():
        w=list(map(int,r.split()))
        s=w[7]//8
        def incident(x):
            return x//8==s or x//8 ^ (1<<(x%8))==s
        if sum(incident(x-1024)for x in w[:7])==2:
            p.add(tuple(w[:12]))
    a=sorted(p)
    return [a[i*len(a)//min(len(a),12)] for i in range(min(len(a),12))]
def run(t):
    st=cpu();verifier(t)
    cand=[]
    with (t/'literal').open('wb')as f:
        for n in (4,5,6,7):
            q=json.loads((D/f'geo1{n}.json').read_bytes())['checked']
            for name,(_,_,sg)in q.items():
                raw=(t/name).read_bytes()
                assert g.sha(raw)==sg
                f.write(raw)
                if n==7:cand+=sample(raw)
    assert cand
    data=''.join(' '.join(map(str,r))+'\n'for r in cand).encode()
    b=sp.run([t/'brute'],input=data,check=True,capture_output=True)
    (t/'raw').write_bytes(b.stdout)
    prob,keep=map(int,b.stderr.split())
    assert prob==len(cand)*(438*437*436//6) and keep==b.stdout.count(b'\n')
    ans=dict(prefixes=[list(w)for w in cand],trials=prob,passed=keep,hash=g.sha(b.stdout))
    print(prob,keep,cpu()-st,flush=True)
    assert g.sha((t/'single.txt').read_bytes())==json.loads((D/'single.json').read_text())['checked'][1]
    for name in ('literal','raw'):
        with (t/name).open('rb')as f:
            ans[name]=list(map(int,sp.check_output([t/'verify',t/'single.txt'],stdin=f).split()))
        print(name,ans[name],cpu()-st,flush=True)
    check(D/'audit.json',ans,st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
