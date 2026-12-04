"""Physical completion checks, one positive sample for each exterior count."""
from sweep import *
def build(t):
    src=(t/'v.cpp').read_text()
    for a,b in [
        ("long roots=", "int fixed_word[15];\nlong roots="),
        ("while(cin>>B[0])","for(int &v:fixed_word)cin>>v;\n   while(cin>>B[0])"),
        ("if(z==1){","if(z==1 && fixed_word[m]/8==x){"),
        ("int x=e/8,y=endv(e);\n       if(req", "if(i<15-extra&&e!=fixed_word[i])return;\n       int x=e/8,y=endv(e);\n       if(req"),
        ("if(!quick)inspect(w);", r"""for(int q:w)cout<<q<<" ";cout<<"\n";""")]:
        src=g.replace(src,a,b)
    (t/'print.cpp').write_text(src)
    g.g.cc(t/'print.cpp',t/'print');g.g.cc(D/'alternate.cpp',t/'alternate')
def canon(p):
    words=[tuple(sorted(map(int,r.split())))for r in p.splitlines()]
    assert len(words)==len(set(words))
    return sorted(words)
def run(t,orig=False):
    st=g.cpu();rows=[]
    if orig:
        cases={}
        for n,b in [(7,22),(6,26),(5,26)]:
            with (t/f'w{n}-{b}').open('rb')as f:
                for line in f:
                    w=list(map(int,line.split()));m=14-n;x=w[m]//8+128
                    k=sum(x in {e//8,e//8+2**(e%8)} for e in w[:m])
                    cases.setdefault((n,b,k),w)
                    if all((n,b,h)in cases for h in range(3)):break
        assert len(cases)==9
    else:
        old=json.load(gzip.open(D/'controls.gz'))['checked']
        cases={tuple(row[0]):row[1]for row in old}
    for key,w in sorted(cases.items()):
        n,b,k=key;m=14-n
        seed=' '.join(map(str,w))+'\n'
        data=seed+' '.join(str(e-1024)for e in w[:m])+'\n'
        a=canon(g.sp.check_output([t/'print','1',str(m),str(46-b)],
            input=data.encode(),stderr=g.sp.DEVNULL))
        assert tuple(sorted(w))in a
        h=canon(g.sp.check_output([t/'alternate'],input=seed.encode()))
        assert a==h
        print(n,b,k,len(a),g.cpu()-st,flush=True)
        rows.append([list(key),w,len(a),g.g.sha(json.dumps(a).encode())])
    write('controls',rows,st)
if __name__=='__main__':
    if not __debug__: raise ValueError
    t=Path(sys.argv[1]);build(t);run(t,'--original'in sys.argv)
