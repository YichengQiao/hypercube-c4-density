from alone import *
def run(t):
    s=(D/'../arms/geo.py').read_text().split('def build(t):')[1].split("    (t/'g.cpp')")[0]
    env={'J':D.parents[1]}
    exec('if True:'+s,env)
    cc(t,'tied',env['s']+(D/'tied.cpp').read_text())
    for j,base in enumerate(['one','many']):
        t0=cpu();obj=json.loads((D/'positive.json').read_text())['checked']['all'+str(j)]
        src=(t/f'all{j}').read_bytes()
        assert g.sha(src)==obj[1]
        q=sp.run([t/'tied'],input=src,check=True,capture_output=True)
        a=list(map(int,q.stderr.split()))
        assert a[-1]==q.stdout.count(b'\n') and a[2]==a[3] and sum(a[:3])==obj[0]
        (t/(base+'.txt')).write_bytes(q.stdout)
        print(a,cpu()-t0,flush=True)
        receipt(D/(base+'.json'),dict(checked=[a,g.sha(q.stdout)],cpu=cpu()-t0))
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
