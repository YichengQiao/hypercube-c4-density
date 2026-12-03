from bank import *
def run(t):
    st=cpu()
    env=dict(a.__dict__)
    s=(a.D/'zero.py').read_text().split('def run(t):')[1].split('    cc(t,')[0]
    exec('def gen(t):'+s+'    return s',env)
    s=env['gen'](t)
    for b,c in [('55','57'),('110','114'),('257','255'),('96);','100);'),('h<5','h<1'),
                ('while(cin>>w[0]){', 'string line;while(getline(cin,line)){ istringstream in(line);in>>w[0];'),
                ('if(i)cin>>w[i];','if(i)in>>w[i];'),('for(int e:all_edges){','int e;while(in>>e){')]:
        s=edit(s,b,c)
    cc(t,'project','#include <sstream>\n'+s)
    src=(t/'grp.txt').read_bytes()
    q=json.loads((D/'groups.json').read_bytes())['checked']
    assert sha(src)==q[1]
    p=sp.run([t/'project'],input=src,capture_output=True,check=True)
    a0=list(map(int,p.stderr.split()));assert a0[0]==q[0][-1] and a0[-1]==p.stdout.count(b'\n')
    (t/'finish.txt').write_bytes(p.stdout)
    print(a0,cpu()-st)
    rep(D/'finish.json',dict(checked=[a0,sha(p.stdout)],cpu=cpu()-st))
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
