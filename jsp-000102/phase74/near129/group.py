from atlas import *
def seal(f):
    with f.open('rb')as g:return hashlib.file_digest(g,'sha256').hexdigest()
def run(o):
    t=cpu();w=o.work
    g=w/'group10';i=w/'index10';rows=w/'keep1.txt'
    src=json.loads((D/'keep1.json').read_bytes())['checked']
    assert seal(rows)==src['sha']
    def build(s):
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/(s+'.cpp'),'-o',w/s],check=True)
    if not o.verify:
        build('group')
        with rows.open('rb')as f:subprocess.run([w/'group',w,'10'],stdin=f,check=True)
    build('bind')
    result=list(map(int,subprocess.check_output([w/'bind',rows,g,i],timeout=40).split()))
    assert result[1]==src['counts'][1] and result[2]==10
    ck=dict(group=seal(g),index=seal(i),source=src['sha'],audit=result)
    f=D/'group.json';print(ck,cpu()-t)
    if o.record:f.write_text(json.dumps(dict(checked=ck,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert ck==json.loads(f.read_bytes())['checked']
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('--record',action='store_true');p.add_argument('--verify',action='store_true')
    run(p.parse_args())
