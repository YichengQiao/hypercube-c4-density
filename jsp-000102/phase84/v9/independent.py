"""Independent physical quotient and selected radial reconstruction."""
from solve import *
s=(V/'independent.py').read_text().split('def test')[0]
for a,b in [('h+need!=48','h+need!=46'),('d[i]>=7-n','d[i]>=6-n&&eligible(i)'),
    ('if(t+m<4+z)','if(t+m<3+z)'),('7*z-2*t+m+n-7','7*z-2*t+m+n-9'),('n==5','n==4'),
    ('v[7]==7','v[7]==9'),('if(v[i]<7','if(v[i]<9'),('card(w,7)','card(w,9)')]:
    s=edit(s,a,b)
s=edit(s,'Edges sites;',"""Edges sites;
   auto eligible=[&](int i){
     if(d[i])return true;
     for(int j=0;j<7;j++)if(d[i^(1<<j)]==2)return true;
     return false;
   };""")
exec(s)
def run(t):
    st=cpu();make(t)
    steps={}
    file=(t/'all.txt').read_bytes()
    assert g.sha(file)==json.loads((D/'all.json').read_bytes())['checked'][1]
    with (t/'sample').open('wb')as f, (t/'literal').open('wb')as h:
        for zn in ('34','35','36','24','25','26'):
            z,n=map(int,zn)
            obj=json.loads((D/f'geo{zn}.json').read_bytes())['checked']
            for m,b in rows(z,n):
                k=f'w{z}_{n}_{b}'
                r,u,digest=obj[k]
                words=(t/k).read_bytes()
                assert g.sha(words)==digest
                h.write(words)
                raw=(t/f'b{m}-{b}').read_bytes()
                assert g.sha(raw)==u
                src=raw.splitlines()
                if not src:continue
                count=min(len(src),{'26':16}.get(zn,len(src)))
                sel=[src[len(src)*j//count]for j in range(count)]
                buf=b'\n'.join(sel)+b'\n'
                args=[str(z),str(m),str(46-b)]
                expected=r[3] if count==len(src) else int(sp.run([t/'go',*args,'pilot'],input=buf,check=True,capture_output=True).stderr.split()[2])
                p=sp.check_output([t/'reverse',*args],input=buf)
                assert len(p.splitlines())==expected,(k,len(p.splitlines()),expected)
                f.write(p);steps[k]=[len(src),count,expected,g.sha(p)]
                print(k,count,expected,cpu()-st,flush=True)
    ans=[]
    for k in ('literal','sample'):
        with (t/k).open('rb')as fh:
            ans.append(list(map(int,sp.check_output([t/'verify',t/'all.txt'],stdin=fh).split())))
    print(ans,flush=True)
    check(D/'independent.json',[steps,ans],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve())
