"""Alternate radial generation for z=1. Use a deterministic stratified sample."""
from independent import *
def run(t):
    st=cpu()
    make(t)
    steps={}
    with (t/'sample').open('wb')as f,(t/'main-samples').open('wb')as dst:
        for n in (5,6,7):
            for m,b in rows(1,n):
                k=f'b{m}-{b}'
                src=(t/k).read_bytes().splitlines()
                if not src:continue
                count=min(len(src),{5:320,6:32,7:1}[n])
                ids=[len(src)*j//count for j in range(count)]
                buf=b'\n'.join(src[i]for i in ids)+b'\n'
                args=['1',str(m),str(50-b)]
                ref=sp.run([t/'go',*args],input=buf,check=True,capture_output=True)
                expected=int(ref.stderr.split()[2])
                dst.write(ref.stdout)
                p=sp.check_output([t/'reverse',*args],input=buf)
                assert len(p.splitlines())==expected
                f.write(p)
                steps[k]=[len(src),count,expected,g.sha(p)]
                print(k,count,expected,cpu()-st,flush=True)
    with (t/'sample').open('rb')as fh:
        ans=list(map(int,sp.check_output([t/'verify',t/'main-samples'],stdin=fh).split()))
    print(ans)
    check(D/'sample.json',[steps,ans],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
