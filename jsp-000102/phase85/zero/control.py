from bank import *
def run(t):
    st=cpu()
    src=(t/'grp.cpp').read_text()
    s=(D/'groups.cpp').read_text().replace('  auto [it,fresh]', '  control(key,A,live);\n  auto [it,fresh]')
    cc(t,'control',src.replace('#include "groups.cpp"',(D/'control.cpp').read_text()+'\n'+s))
    with open(t/'w14','rb')as x:
        q=sp.run([t/'control'],stdin=x,capture_output=True,check=True)
    checked=[list(map(int,q.stderr.split())),sha(q.stdout),len(q.stdout)]
    assert checked==json.loads((D/'groups.json').read_text())['checked']
    rep(D/'control.json',dict(checked=checked,cpu=cpu()-st))
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
