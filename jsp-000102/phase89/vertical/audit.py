"""Independently match every literal chart and a stratified physical sample."""
from solve import *
s=(J/'phase84/v9/independent.py').read_text().split('def run(t)')[0]
s=edit(s,"('h+need!=48','h+need!=46')",'''("'h+need!=50')","'h+need!=48')")''')
s=edit(s,"if(d[i])","if(d[i]||z==1)")
exec(s)
def audit(t,q):
    st=cpu()
    if '--reuse' not in sys.argv: make(t)
    if q=='17':
        cc(t,'brute',(J/'phase84/one9/brute.cpp').read_text().replace('==110','==114').replace('!=55','!=57'))
        env={}
        exec('def sample(raw):'+(J/'phase84/one9/audit.py').read_text().split('def sample(raw):')[1].split('def run(t):')[0],env)
    f=t/(q+'.txt')
    assert g.sha(f.read_bytes())==json.loads((D/(q+'.json')).read_text())['checked'][1]
    ns=['34','35','36','24','25','26'] if q=='large' else [q]
    steps={};num=0
    with (t/(q+'.input')).open('wb')as out:
        for a in ns:
            z,n=map(int,a);m=15-z-n
            for k,(info,h,sg) in json.loads((D/f'geo{a}.json').read_text())['checked'].items():
                words=(t/k).read_bytes()
                assert g.sha(words)==sg
                out.write(words);num+=info[-1]
                if n==7:
                    pre=env['sample'](words)
                    b0=''.join(' '.join(map(str,w))+'\n' for w in pre).encode()
                    p=sp.run([t/'brute'],input=b0,check=True,capture_output=True)
                    tries,ok=map(int,p.stderr.split())
                    assert tries==len(pre)*(438*437*436//6) and ok==p.stdout.count(b'\n')
                    steps[k]=[info[3],len(pre),tries,ok,g.sha(p.stdout),list(map(list,pre))]
                    out.write(p.stdout)
                    continue
                b=int(k.split('_')[-1])
                raw=(t/f'b{m}-{b}').read_bytes()
                assert g.sha(raw)==h
                src=raw.splitlines()
                count=min(len(src),{4:128,5:16,6:1}[n])
                if not count:continue
                buf=b'\n'.join(src[len(src)*j//count]for j in range(count))+b'\n'
                args=[str(z),str(m),str(48-b)]
                expected=int(sp.run([t/'go',*args,'pilot'],input=buf,check=True,capture_output=True).stderr.split()[2])
                p=sp.check_output([t/'reverse',*args],input=buf)
                ok=p.count(b'\n')
                assert ok==expected or (z==1 and n==6 and ok<=expected),(k,ok,expected)
                out.write(p)
                steps[k]=[len(src),count,expected,ok,g.sha(p)]
    with (t/(q+'.input')).open('rb')as fh:
        ans=list(map(int,sp.check_output([t/'verify',f],stdin=fh).split()))
    assert ans[2]+ans[3]==num+sum(b[3]for b in steps.values())
    print(q,num,ans,flush=True)
    check(D/f'audit-{q}.json',[steps,num,ans],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    audit(Path(sys.argv[1]),sys.argv[2])
