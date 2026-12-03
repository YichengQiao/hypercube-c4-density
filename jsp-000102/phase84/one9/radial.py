"""Independent radial placement tests for all n=4 and sampled n=5,6."""
from solve import *
src=(D.parent/'v9/independent.py').read_text().split("def run(t):")[0]
src=edit(src,'d[i]>=6-n&&eligible(i)','d[i]>=6-n')
exec(src)
def test(t):
    st=cpu()
    make(t)
    rows={}
    with (t/'radial').open('wb') as f:
        for n in (4,5,6):
            obj=json.loads((D/f'geo1{n}.json').read_bytes())['checked']
            for k,(info,u,_)in obj.items():
                if not info[3]:continue
                b=int(k.split('_')[-1]);m=14-n
                raw=(t/f'b{m}-{b}').read_bytes()
                assert g.sha(raw)==u
                src=raw.splitlines()
                count=min(len(src),[20000,128,2][n-4])
                buf=b'\n'.join(src[len(src)*j//count]for j in range(count))+b'\n'
                args=['1',str(m),str(46-b)]
                if count==len(src):expected=info[3]
                else:expected=int(sp.run([t/'go',*args,'pilot'],input=buf,check=True,capture_output=True).stderr.split()[2])
                p=sp.check_output([t/'reverse',*args],input=buf)
                ok=p.count(b'\n');assert ok<=expected and (n==6 or ok==expected)
                f.write(p);rows[k]=[count,expected,ok,g.sha(p)]
                print(k,count,ok,cpu()-st,flush=True)
    with (t/'radial').open('rb')as fh:
        ans=list(map(int,sp.check_output([t/'verify',t/'single.txt'],stdin=fh).split()))
    print(ans,flush=True)
    check(D/'radial.json',[rows,ans],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    test(Path(sys.argv[1]).resolve())
